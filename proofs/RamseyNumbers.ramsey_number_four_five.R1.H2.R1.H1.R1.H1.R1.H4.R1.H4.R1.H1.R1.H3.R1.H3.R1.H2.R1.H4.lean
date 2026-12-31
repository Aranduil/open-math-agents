import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4
open private Key Refutes Batch batch_cons empty_batch checkSymTree cubeToCls
  CTree CTree.leaf isAutWord m8Word refuteSubtree_sound from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1
open Finset SimpleGraph

private def autsM0 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK0 : autsM0.all (isAutWord 8 m8Word) = true := by decide
private def autsA0 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 3, 4, 6, 5]]
private theorem autsAOK0 : autsA0.all (isAutWord 7 944196) = true := by decide
private def autsB0 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 4, 3, 5, 6]]
private theorem autsBOK0 : autsB0.all (isAutWord 7 1041568) = true := by decide
private def specs0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private def tags0 : List Nat := [0x5aa710005a8710005e4710005e2710, 0x5aa810005e4810005e2810005a2810, 0x5e9310005eb210005e4910005e2910, 0x5e6618005e461800564618005e2618, 0x526818005e2818005a2818005e8618, 0x5e9318005eb218005e8818005e6818, 0x5e8520005e6520005e4520005e2520, 0x5e4720005e2720005a2720005ea520, 0x5e6920005e4920005e2920005e6720, 0x5e4828005e2828005a2828005e9320, 0x5eb228005ea828005e8828005e6828, 0x5eb230005e6730005e2730005e9328, 0x5e9340005e9338005eb238005e9330, 0xb90620108906201005e9348005eb248, 0xac462010b9462010b14620108946201, 0xac4a2010a44a2010b9882010bd86201, 0xad222010ace22010a4a220109ca2201, 0x9ca23010bd8e3010a48e3010b9ca301, 0xba0c4010ad223010ace23010a4a2301, 0xbd904010acd04010a49040109c90401, 0x9ca25010ba4e5010a4a240109ca2401, 0xba506010ad225010ace25010a4a2501, 0xa4a260109ca26010a49060109c90601, 0xba50701092507010ad226010ace2601, 0xa4a27010bd907010ad1070109c90701, 0xa4a280109ca280109c928010ace2701, 0xace29010a4a290109ca29010b4e4801, 0x240000000c000000040ad22901, 0x554000003340000011400000034, 0x994000007740000056c00000564, 0x9e4000009cc000009b4000009a4, 0xbb400000abc00000ab4000009f4, 0xdd4]
private def chunks0_0 : List Nat := [0xc41004178808101060960090041420c4100676834350037247478191f5325003723226a6b36240023352423002451226c6d3624002524526c2224006e733737, 0x43440c01007880010660010013164b4917230022532021002061212000371f33642100371f20324d65212000372322666b362200272a55572c2a0009060b4344, 0x4b1706003e1811485a0506003e380f050072740512263a0200352a212338094502010100352a215f613364013b3e13162f2e4b46595d0e0100090101000b0a01, 0x3b273f2d1c544e1a0100016935410e0a383b20273912473d0403086203000e133c174849180e0041383b27402b2c1d544f1b0e0001354113392721060a000649, 0x3031105e480d08005b5c310400090b43440c0300350103740401004139133b2954562c040001354127033b13484a1703003415683b27030035416901020a0338, 0x4040004050400370103062408587675193b056f700d7106000518484a170500371f602408003804060514484a170600494b1705003e0d040508305d04003e38, 0x61f76757e7924056f707a7f717b0d7c587d1305000137246053281954552d060001068002010037777802080a4c2e020050631e0a0001030604222060060038, 0x50103020100060401070100040906000380050004030300050404003725061f76751905033b05003725]
private def tree0 : CTree := CTree.leaf 8 8 255 63 59 21 tags0 (chunks0_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check0 : checkSymTree 944196 1041568 autsM0 autsA0 autsB0 specs0 (cubeToCls []) tree0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close0 : Refutes (944196, 1041568, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs0 tree0 autsMOK0 autsAOK0 autsBOK0 check0

private def autsM1 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK1 : autsM1.all (isAutWord 8 m8Word) = true := by decide
private def autsA1 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 3, 4, 6, 5]]
private theorem autsAOK1 : autsA1.all (isAutWord 7 944196) = true := by decide
private def autsB1 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6]]
private theorem autsBOK1 : autsB1.all (isAutWord 7 1021600) = true := by decide
private def specs1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private def tags1 : List Nat := [0x5e2810005e6710005e4710005e2710, 0x5e2910005e6810005a6810005e4810, 0x5e9310005eb210005e6910005e4910, 0x5e6618005e4618005e2618005eb410, 0x5e2918005e6818005e4818005e2818, 0x5e9318005eb218005e6918005e4918, 0x5e2720005e6520005e4520005e2520, 0x5e4920005e2920005e6720005e4720, 0x5e6628005e4628005e2628005e6920, 0x5e6828005e4828005e2828005a2828, 0x5e2730005eb428005e9328005eb228, 0x5e9330005eb230005e6730005e4730, 0x5eb240005e9338005eb238005eb430, 0x8906201005e9348005eb248005e9340, 0xb946201089462010b90620109906201, 0xac4a2010a44a2010b9882010ac46201, 0x9ca22010ac4c2010a44c2010bd8a201, 0xb9ca30109c883010ace22010a4a2201, 0xace23010a4a230109ca230109c8e301, 0xba4e50109ca240109c904010ba0c401, 0xa4a25010ac525010a45250109c8e501, 0xa4526010ac506010ba506010ace2501, 0xa4a260109ca260109c926010ac52601, 0x9c907010ac507010ba507010ace2601, 0xace27010a4a270109ca270109c92701, 0xb5248010a4a280109ca280109c92801, 0x40ace29010a4a290109ca2901, 0x12400000034000000240000000c, 0x174000001640000014c0000013c, 0x56c000005640000055400000334, 0xdd400000bb40000099400000774]
private def chunks1_0 : List Nat := [0x40f8c141daecb76360a80952cc1800e101f40029156dad0214000b218e84069d4de90070d9d3c407e7eb9e01ba19e7ccd3a4ae780d9d5c38, 0xa1f28900550082c2e30a12081e12e00a882858c0b2ef4a002bf291612800448a30b00705691f7ce8a181e5e6162168a807ce878f00da795, 0x20a161718617902603f56200384050bc83e2668adbbb7a21201c154021df0e3cb9961718614150e131140117490b05002a804161718509, 0xacf93012c2c2c6cc1c480ecec240aaaaa3f1a25f3a488c75b0801c080955554eddfc1c366af27513848052aea0401ebd8109780802a80408, 0x80042214bc65e4c52bb41400226cd9da9400104a218bd6dd48ba88c002020cac9d366ced4600088d15bb8c0600082515bb8c05007020219, 0x1a39e160434009702967af1dfa73e5c388d0027164643000ab77180a00e04f95eb455d60ba1621a71d0f2124500f30c5000822809001048a, 0x1c4b21000383c61c00512cc38006302800425c1c060008a7c0800802080801234b0b0a0a30707801001422b0d002868a002422cf4319e3, 0xf3818010040800e086830806735d19d286820400507dc18007e818006e3c0500141093c080070424e87002018a1ad095f30444000211e0a, 0x8304e408006345130600402]
private def tree1 : CTree := CTree.leaf 7 7 127 63 62 18 tags1 (chunks1_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check1 : checkSymTree 944196 1021600 autsM1 autsA1 autsB1 specs1 (cubeToCls []) tree1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close1 : Refutes (944196, 1021600, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs1 tree1 autsMOK1 autsAOK1 autsBOK1 check1

private def autsM2 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK2 : autsM2.all (isAutWord 8 m8Word) = true := by decide
private def autsA2 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]]
private theorem autsAOK2 : autsA2.all (isAutWord 7 944204) = true := by decide
private def autsB2 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 3, 5, 1, 6, 2, 4]]
private theorem autsBOK2 : autsB2.all (isAutWord 7 1788704) = true := by decide
private def specs2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private def tags2 : List Nat := [0x5aa710005e671000526710005e4710, 0x5e681000526810005e4810005a4810, 0x526910005e4910005a491000568810, 0x5eb31000569310005ed210005e6910, 0x5ec918005ea61800566618005ed510, 0x5aa520005e652000526520005e4520, 0x5e4628005ed520005ec92000566920, 0x5e4828005a4828005e662800526628, 0x5ed22800568828005e682800526828, 0x566730005ed528005eb32800569328, 0x5eb330005ec730005ea730005e6730, 0xb9062010b10620109906201005ed548, 0xb9882010b1882010a98820109988201, 0x9ca22010bc4a2010b44a2010ac4a201, 0xbd222010b5222010b4e22010aca2201, 0x920c4010b9ca3010b1ca3010a9ca301, 0x9c904010ac8c4010ba0c4010aa0c401, 0xb24e50109a4e5010bd104010b4d0401, 0xb4e25010aca250109ca25010ba4e501, 0x9a50601092506010bd225010b522501, 0xb4d060109c906010ba506010aa50601, 0xb4d070109c907010ba507010bd10601, 0xbd128010b4d280109c928010bd10701, 0x23e000000ee]
private def chunks2_0 : List Nat := [0xbd75e379899a8f70ea5a450b1897604deaa0921f0a293eb201402f5d78de6266a3dc3a96d0a9780c57200a749557a84228b0a005e992924c, 0x7a1005dbcde62696926bc6a3dc3a144cf1d6854bc0868029bab1508a017ae8a78de6266a3d8962e4e30943460d0324c05e989a5a2414c980, 0x72280040a2405d2241d050176f37989a58a38d0a9708890440802f5d6f3134b4935e351e28e342ec4eae2ae1d55a4250c40b14d9a8320904, 0x6ae47364eea4d2020c308ae14015bd28c801f75d17003eebb2c009914a54012bd3898020453920026f5d6a4400fbd75b10002820e1e004dd, 0x64140042a5cb05224c6c7a16d48258b6cd1463800a2a109172c40c8f0a2c6c7040df8eb3083da3f6cd145e1400a2e1068b0c22d0e017ae85, 0x1b1c103b208012085cb150a1e4dc063238900648053e04280085c512032458db40400a2e10083ae040090a4480f085c90e920ec2b6750c2c, 0x6080810008217100800208283030054b170814389]
private def tree2 : CTree := CTree.leaf 7 7 127 63 33 35 tags2 (chunks2_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check2 : checkSymTree 944204 1788704 autsM2 autsA2 autsB2 specs2 (cubeToCls [(43, true), (29, false), (99, true), (71, false)]) tree2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close2 : Refutes (944204, 1788704, [(43, true), (29, false), (99, true), (71, false)]) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [(43, true), (29, false), (99, true), (71, false)] hc specs2 tree2 autsMOK2 autsAOK2 autsBOK2 check2

private def autsM3 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK3 : autsM3.all (isAutWord 8 m8Word) = true := by decide
private def autsA3 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]]
private theorem autsAOK3 : autsA3.all (isAutWord 7 944204) = true := by decide
private def autsB3 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6]]
private theorem autsBOK3 : autsB3.all (isAutWord 7 1021600) = true := by decide
private def specs3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3)]
private def tags3 : List Nat := [0x5e2810005e6710005e4710005e2710, 0x5e4910005e2910005e6810005e4810, 0x5e2618005eb410005e9310005eb210, 0x5e2918005e2818005e6618005e4618, 0x5e9318005eb218005e6918005e4918, 0x5e6520005e4520005e2520005eb418, 0x5e6920005e4920005e2920005e2720, 0x5e2828005e6628005e4628005e2628, 0x5e9328005eb228005e6828005e4828, 0x5e6730005e4730005e2730005eb428, 0x5eb248005eb438005e9330005eb230, 0x89462010b90620108906201005e9348, 0xb9882010ac462010a4462010b946201, 0x9ca22010ac4c2010ac4a2010a44a201, 0xb9ca30109c883010ace22010a4a2201, 0x9ca230109c8e3010ac4e3010a44e301, 0x9c904010ba0c4010ace23010a4a2301, 0xa4a250109ca25010ac525010ba4e501, 0x9c926010ac526010ba506010ace2501, 0xba507010ace26010a4a260109ca2601, 0x9ca290109ca280109ca270109c90701, 0xc000000040ace29010a4a2901, 0x334000001140000003400000024, 0x7740000056c0000056400000554, 0x9cc000009b4000009a400000994, 0xabc00000ab4000009f4000009e4, 0xdd400000bb4]
private def chunks3_0 : List Nat := [0x38c5e2b04644d2740ce0070e452b00badb02c6e2992a7001c26560950109f1456f4e005c6969136b0e563600e127670054aab5680af7172e, 0x16d81c5eac4ba70f0a8206de1850d45c804ca9ba96e00e5b2abd5821349d032a0158974e219d54dd4b8013672a54010050d4dc005d6d816, 0xce0380088db4948d45856878fcd0c017b4181404790902001629d0301a808702030e90212801000b081040172b1209d03a465bc30a1a882, 0x5c5aede097d18915196ac080171a33144c790905005c668452e8d0c9128a98900662d046824a231104805ce413c02ac1890e59ab64a0c001, 0x1400e3454254c09e386000abda2a12a53cf5039f8a00bda0d12017030870dd88b64cdfc38b3dec7a2d6419965661e10003120c02f6210480, 0x2262ab202168100101b4142628520a96a9592c580b6349b3845048b642400d2708e5b60d061d8a2488e25304808104a0d00101b4145530c, 0x282080418602001600400382b4140030808282001c1aeb21c0035d603800e0c48300085070004203041c482000c582]
private def tree3 : CTree := CTree.leaf 7 7 127 63 50 23 tags3 (chunks3_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check3 : checkSymTree 944204 1021600 autsM3 autsA3 autsB3 specs3 (cubeToCls []) tree3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close3 : Refutes (944204, 1021600, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs3 tree3 autsMOK3 autsAOK3 autsBOK3 check3

private def autsM4 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK4 : autsM4.all (isAutWord 8 m8Word) = true := by decide
private def autsA4 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]]
private theorem autsAOK4 : autsA4.all (isAutWord 7 944204) = true := by decide
private def autsB4 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 5, 4, 6], [0, 2, 1, 3, 4, 5, 6], [0, 2, 1, 3, 5, 4, 6], [3, 4, 5, 0, 1, 2, 6], [3, 4, 5, 0, 2, 1, 6], [3, 5, 4, 0, 1, 2, 6], [3, 5, 4, 0, 2, 1, 6]]
private theorem autsBOK4 : autsB4.all (isAutWord 7 2072048) = true := by decide
private def specs4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private def tags4 : List Nat := [0x5eb250005e9250005ed150005eb150, 0x5ed350005eb350005e9350005ed250, 0x566f58005e2f58005a6c5800566c58, 0x5ed258005eb258005e8f58005a6f58, 0x5e3060005ed358005eb358005e9358, 0x5a706000567060005a506000565060, 0x5ed260005eb260005ed160005e9060, 0x5ed178005eb178005ed360005eb360, 0x5e9378005ed278005eb278005e9278, 0x5ed180005eb180005ed378005eb378, 0x5e9380005ed280005eb280005e9280, 0x5b08200043082005ed380005eb380, 0x658820004c0820006b08200063082, 0x4c1020006a902000629020004a902, 0x632820005b2820004b28200065902, 0x4c38a00065d020004c3820006b282, 0x4c32a00065d120004c39200065d0a, 0x4c3b200065d2a0004c3aa00065b2a, 0x134c0000133c0000133400065d32, 0x14540000144c0000144400001354, 0x1464]
private def chunks4_0 : List Nat := [0x5b2460050ad74810001847c080850cd43b8114179572598bc1a1c0307630400080e8b80e002039ecc300061270500183887e100030815f83, 0x8e0800308143be0c0414a1229a4b02002037c042860e0893a94d9c8d13366090049c9712c0900184590308f811814c490022489c1220042c, 0x14186041c0484e201444515182000c606000c20500214aa92100017ac8103091901f8e0c002071888b1d007908210023448638300912a6, 0x8207240800620180040d38200143480400381060808018124372808c89150c100386a10a0074dc212001373c241003276189]
private def tree4 : CTree := CTree.leaf 7 7 127 63 33 19 tags4 (chunks4_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check4 : checkSymTree 944204 2072048 autsM4 autsA4 autsB4 specs4 (cubeToCls []) tree4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close4 : Refutes (944204, 2072048, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs4 tree4 autsMOK4 autsAOK4 autsBOK4 check4

private def autsM5 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK5 : autsM5.all (isAutWord 8 m8Word) = true := by decide
private def autsA5 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 3, 4, 6, 5]]
private theorem autsAOK5 : autsA5.all (isAutWord 7 944196) = true := by decide
private def autsB5 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6]]
private theorem autsBOK5 : autsB5.all (isAutWord 7 1045936) = true := by decide
private def specs5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private def tags5 : List Nat := [0x5e9210005e2910005e2810005e2710, 0x5e2618005eb310005e9310005eb210, 0x5eb218005e9218005e2918005e2818, 0x5e2720005e2520005eb318005e9318, 0x5e9328005eb228005e9228005e2920, 0x5e9330005eb230005e9230005eb328, 0x5e9348005eb248005e9248005eb330, 0x89462010b90620108906201005eb348, 0xad2220109ca22010b9882010b946201, 0xba0c4010ad2230109ca23010b9ca301, 0xad2250109ca25010ba4e50108a4e501, 0x8a507010ad2260109ca26010ba50601, 0x40ad2290109ca29010ba50701, 0x11400000034000000240000000c, 0x1640000014c0000013c00000124, 0x334000001a40000019c00000184, 0x7740000056c0000056400000554, 0xab4000009940000089c00000894, 0xb0400000af400000adc00000acc, 0xbec00000bd400000bc400000bb4, 0xcd400000c2c00000c1c00000c04, 0xdd400000d0c00000cfc00000ce4, 0xeec00000dec00000de400000ddc, 0xf1c00000f0400000efc00000ef4, 0xf7c00000f6400000f4c00000f34, 0xf8c]
private def chunks5_0 : List Nat := [0x6ad9bc48b0a343125d68a3000bd8ba415311e82f0930aca15585c0104a3c9135860017346d99700c8e1d665c01610b8c195e580162e21796, 0x2c6271401a09831ec0f202950900d04da2f6c4803059a0a5a267549f568562746bd2a62404286415122600a2b244d6120050aac2800b34, 0xca060418e4079154040658f3430206058810111c223e203002c245a8081428005342800c8c20548100060e90300447c51616005261a3938a, 0x20079204000b483123cdb17325fc78316102000d8040c20b02000d8065d4b0916dfc972ea53b96f263d7c0c003cb64180b1681806878100, 0x1420104040010678080082c20008150850004505000c2040005c0300d0281082d082]
private def tree5 : CTree := CTree.leaf 7 7 127 63 38 19 tags5 (chunks5_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check5 : checkSymTree 944196 1045936 autsM5 autsA5 autsB5 specs5 (cubeToCls []) tree5 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close5 : Refutes (944196, 1045936, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs5 tree5 autsMOK5 autsAOK5 autsBOK5 check5

private def autsM6 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK6 : autsM6.all (isAutWord 8 m8Word) = true := by decide
private def autsA6 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]]
private theorem autsAOK6 : autsA6.all (isAutWord 7 944204) = true := by decide
private def autsB6 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 3, 2, 4, 5, 6], [0, 4, 2, 3, 1, 5, 6], [0, 4, 3, 2, 1, 5, 6]]
private theorem autsBOK6 : autsB6.all (isAutWord 7 1029280) = true := by decide
private def specs6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3)]
private def tags6 : List Nat := [0x5e9350005eb250005e2e50005e2d50, 0x5e6f58005e4f58005e2f58005e2c58, 0x5e9360005eb260005e9358005eb258, 0x5eb268005e3068005e6f68005e4f68, 0x5e6f70005e4f70005e2f70005e9368, 0x5e9370005eb270005e3070005eaf70, 0x5e9380005eb280005e9378005eb278, 0x6a18a0004c3820006b2820006b082, 0x5438a0004c38a0004c20a0004c18a, 0x4c3920006a1920005d38a0005cb8a, 0x43a1a0005d3920005cb9200054392, 0x5d39a0005cb9a0005439a0004c39a, 0x5d3a20005cba2000543a20004c3a2, 0x5d3aa0005cbaa000543aa0004c3aa, 0x5d3b20005cbb2000543b20004c3b2, 0x10140000100400000ffc00000ff4, 0x143400001324000010240000101c]
private def chunks6_0 : List Nat := [0x6c343000e207211c003866ad8d0700d5b9914003090c0088a4a8c489009920922008040604f810110183010c20400bc82d5c448005ec08af, 0x122cf1524ddc1a18001843e098b2302c03d122402c130848012fe08900f5f401201027122c285003462a502c58056a458d0004e9e0c28d0e, 0xa0c1002c24697060080f0400305180468b04789071420a22020101d160800c1a04f1324d5b1a0200203027c29704cda1802019b43034017, 0x182026c0800208100080810072e8e04000c0840601dbc3810001040c002]
private def tree6 : CTree := CTree.leaf 7 7 127 63 36 14 tags6 (chunks6_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check6 : checkSymTree 944204 1029280 autsM6 autsA6 autsB6 specs6 (cubeToCls []) tree6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close6 : Refutes (944204, 1029280, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs6 tree6 autsMOK6 autsAOK6 autsBOK6 check6

private def autsM7 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK7 : autsM7.all (isAutWord 8 m8Word) = true := by decide
private def autsA7 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 3, 4, 6, 5]]
private theorem autsAOK7 : autsA7.all (isAutWord 7 944196) = true := by decide
private def autsB7 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 5, 4, 6], [0, 2, 1, 3, 4, 5, 6], [0, 2, 1, 3, 5, 4, 6], [3, 4, 5, 0, 1, 2, 6], [3, 4, 5, 0, 2, 1, 6], [3, 5, 4, 0, 1, 2, 6], [3, 5, 4, 0, 2, 1, 6]]
private theorem autsBOK7 : autsB7.all (isAutWord 7 2072048) = true := by decide
private def specs7 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private def tags7 : List Nat := [0x5ed150005eb1500003a04b0003604b, 0x5e9350005ed250005eb250005e9250, 0x5e8f58005e2f58005ed350005eb350, 0x5eb358005e9358005ed258005eb258, 0x5e3068005e9060005e3060005ed358, 0x5e9278005ed178005eb178005e9068, 0x5eb378005e9378005ed278005eb278, 0x5e9280005ed180005eb180005ed378, 0x5eb380005e9380005ed280005eb280, 0x6a9020006b08200069882005ed380, 0x4c30a00065d020004c3820006b282, 0x5399200065d0a0004c38a00065b0a, 0x65d2a0004c3aa00065b2a0004c32a, 0xff400065d320004c3b2]
private def chunks7_0 : List Nat := [0x699c20c4d181b31002c532f350b8600e46e1400966731000976b30c06dc774080142a8310104014824a082005187ac5, 0x8b1130c0081a0200c1020801f5786083c7264200b12030024ad8b00418a00421e8752401072001a39361c07e2975180, 0x308b0100204d0400892ad0800810c300f42f0c0042142002dc20030660400c218b1070c0515c0700218448200c235180, 0xc1]
private def tree7 : CTree := CTree.leaf 6 6 63 63 32 10 tags7 (chunks7_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check7 : checkSymTree 944196 2072048 autsM7 autsA7 autsB7 specs7 (cubeToCls []) tree7 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close7 : Refutes (944196, 2072048, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs7 tree7 autsMOK7 autsAOK7 autsBOK7 check7

private def autsM8 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK8 : autsM8.all (isAutWord 8 m8Word) = true := by decide
private def autsA8 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]]
private theorem autsAOK8 : autsA8.all (isAutWord 7 944204) = true := by decide
private def autsB8 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 3, 4, 5, 6]]
private theorem autsBOK8 : autsB8.all (isAutWord 7 1033648) = true := by decide
private def specs8 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private def tags8 : List Nat := [0x5e2e50005a2e50005e2d50005a2d50, 0x5eb350005e9350005eb250005e9250, 0x5eb258005e9258005e2f58005e2c58, 0x5e9268005e3068005eb358005e9358, 0x5e3070005eb368005e9368005eb268, 0x5eb278005e9278005eb270005e9270, 0x5eb280005e9280005eb378005e9378, 0x6a9020006b082005eb380005e9380, 0x6a18a00064c020005d3820004c382, 0x43a1a0006a1920005d38a0004c38a, 0x5d3a20005d39a0004c39a0006e21a, 0x5d3b20004c3b20005d3aa0004c3aa, 0x10240000101c0000100400000ff4, 0x1254000012340000121c00001104, 0x13240000125c]
private def chunks8_0 : List Nat := [0x39a1101656c4009e424e00da9142b340493acd00c20788c03a84c00a30a00cb596ae3005d8b8c00b94e3662c030b98b, 0xc024a80c3810a70c0c411222068410311c5461042103a4103a461041023e9100b2b5260336dcd384432e11cce034451, 0xc51001037c300204c104002072433a3404008390200134200319f3010a40401713d4906005bdd7b01406dcc0500bd43, 0x3101094040]
private def tree8 : CTree := CTree.leaf 6 6 63 63 31 16 tags8 (chunks8_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check8 : checkSymTree 944204 1033648 autsM8 autsA8 autsB8 specs8 (cubeToCls []) tree8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close8 : Refutes (944204, 1033648, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs8 tree8 autsMOK8 autsAOK8 autsBOK8 check8

private def autsM9 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK9 : autsM9.all (isAutWord 8 m8Word) = true := by decide
private def autsA9 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]]
private theorem autsAOK9 : autsA9.all (isAutWord 7 944204) = true := by decide
private def autsB9 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 4, 3, 5, 6]]
private theorem autsBOK9 : autsB9.all (isAutWord 7 1041568) = true := by decide
private def specs9 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private def tags9 : List Nat := [0x5e2e50005e6d50005e4d50005e2d50, 0x5e9350005eb250005e6e50005e4e50, 0x5e2f68005e9358005eb258005e2c58, 0x5e2f70005e9368005eb268005e3068, 0x5eb270005eb070005e7070005e3070, 0x5eb280005e9378005eb278005e9370, 0x543820004c3820006b282005e9380, 0x5438a0004c38a0006a18a0005d382, 0x4c39a0006a1920005d38a0005cb8a, 0x4c3a20005d39a0005cb9a0005439a, 0x4c3aa0005d3a20005cba2000543a2, 0x4c3b20005d3aa0005cbaa000543aa, 0xff40005d3b20005cbb2000543b2, 0x132400001104]
private def chunks9_0 : List Nat := [0x180d8720519da04140d0e24a56ba54280d0e268a9428025e28900f2e17ca2808a028f0357a32490263e794e3809a43a6, 0x139a32cb9604018904e68c5c508008104004e04005b7080401f621d0c206408011a5d014602fb5614014418401b708, 0x1000c90c00812910c0081c3260200a04100a08200164224e373c58080059442cc20186714524ea080081244690b2e581, 0x40c204d0400ce]
private def tree9 : CTree := CTree.leaf 6 6 63 63 30 9 tags9 (chunks9_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check9 : checkSymTree 944204 1041568 autsM9 autsA9 autsB9 specs9 (cubeToCls []) tree9 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close9 : Refutes (944204, 1041568, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs9 tree9 autsMOK9 autsAOK9 autsBOK9 check9

private def autsM10 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK10 : autsM10.all (isAutWord 8 m8Word) = true := by decide
private def autsA10 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]]
private theorem autsAOK10 : autsA10.all (isAutWord 7 944204) = true := by decide
private def autsB10 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6]]
private theorem autsBOK10 : autsB10.all (isAutWord 7 1045936) = true := by decide
private def specs10 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private def tags10 : List Nat := [0x5eb350005eb250005e2e50005e2d50, 0x5e9358005eb258005e9258005e2c58, 0x5e3068005e2f68005e3060005eb358, 0x5eb368005e9368005eb268005e9268, 0x5eb270005e9270005e3070005e2f70, 0x5eb378005e9378005eb278005e9278, 0x5eb380005e9380005eb280005e9280, 0x4c3820006b2820006a9020006b082, 0x4c38a0006a18a0003a18a0005d382, 0x43a1a0006a1920003a1920005d38a, 0x4c3aa0005d3a20005d39a0004c39a, 0xff40005d3b20004c3b20005d3aa, 0x1104000010240000101c00001004, 0x1324]
private def chunks10_0 : List Nat := [0x10bdb66e40069cb900013c31200408753c0c318b23453b33ce030a0f01352b3809e314500ea8d3e9340390a4e030c71, 0xe2c508a4d10c008f0c48020058c61402241c694600922520034128b2c02d32c04ec556b5301762d4c079f28a00a40a, 0x1010c230100140400111d0400c204100234300212308010309d4120800f0983004184003d04]
private def tree10 : CTree := CTree.leaf 6 6 63 63 32 9 tags10 (chunks10_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check10 : checkSymTree 944204 1045936 autsM10 autsA10 autsB10 specs10 (cubeToCls []) tree10 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close10 : Refutes (944204, 1045936, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs10 tree10 autsMOK10 autsAOK10 autsBOK10 check10

private def autsM11 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK11 : autsM11.all (isAutWord 8 m8Word) = true := by decide
private def autsA11 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 3, 4, 6, 5]]
private theorem autsAOK11 : autsA11.all (isAutWord 7 944196) = true := by decide
private def autsB11 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 3, 4, 5, 6]]
private theorem autsBOK11 : autsB11.all (isAutWord 7 1033648) = true := by decide
private def specs11 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private def tags11 : List Nat := [0x5e9210005e2910005e2810005e2710, 0x5e2618005eb310005e9310005eb210, 0x5e9318005eb218005e9218005e2818, 0x5e2920005e2720005e2520005eb318, 0x5e9328005eb228005e9228005e2628, 0x5e9330005eb230005e9230005eb328, 0x5e9348005eb248005e9248005eb330, 0xb9462010b90620108906201005eb348, 0x9ca23010ad2220109ca22010b988201, 0x9ca25010ba4e5010ba0c4010ad22301, 0xad2260109ca26010ba506010ad22501, 0xad2290109ca29010ba5070108a50701, 0x89c000008940000033400000004, 0xbb4000009ac000009a400000994, 0xd0c00000cfc00000ce400000cd4, 0xdd4]
private def chunks11_0 : List Nat := [0x10500494b36410028c904003b1766b0c0598ac30268420801010bdb830400840800b80801350410058c41a2100147885, 0xdadd39dfacfcec10024061801af71dc0601a6f018008e1a8515a45001083160446a145690c04933a918005f083142008, 0x810de0400720c00710800420c58041a7a8f275]
private def tree11 : CTree := CTree.leaf 6 6 63 63 23 21 tags11 (chunks11_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check11 : checkSymTree 944196 1033648 autsM11 autsA11 autsB11 specs11 (cubeToCls []) tree11 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close11 : Refutes (944196, 1033648, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs11 tree11 autsMOK11 autsAOK11 autsBOK11 check11

private def keys : List Key := [(944196, 1041568, []), (944196, 1021600, []), (944204, 1788704, [(43, true), (29, false), (99, true), (71, false)]), (944204, 1021600, []), (944204, 2072048, []), (944196, 1045936, []), (944204, 1029280, []), (944196, 2072048, []), (944204, 1033648, []), (944204, 1041568, []), (944204, 1045936, []), (944196, 1033648, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem closes : Batch keys := batch_cons close0 (batch_cons close1 (batch_cons close2 (batch_cons close3 (batch_cons close4 (batch_cons close5 (batch_cons close6 (batch_cons close7 (batch_cons close8 (batch_cons close9 (batch_cons close10 (batch_cons close11 (empty_batch))))))))))))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4.closes
