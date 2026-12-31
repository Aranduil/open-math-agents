import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4
open private Key Refutes Batch batch_cons empty_batch checkSymTree cubeToCls
  CTree CTree.leaf isAutWord m8Word refuteSubtree_sound from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1
open Finset SimpleGraph

private def autsM0 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK0 : autsM0.all (isAutWord 8 m8Word) = true := by decide
private def autsA0 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]]
private theorem autsAOK0 : autsA0.all (isAutWord 7 944204) = true := by decide
private def autsB0 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 6, 5], [0, 1, 2, 4, 3, 5, 6], [0, 1, 2, 4, 3, 6, 5], [0, 1, 2, 5, 6, 3, 4], [0, 1, 2, 5, 6, 4, 3], [0, 1, 2, 6, 5, 3, 4], [0, 1, 2, 6, 5, 4, 3], [0, 2, 1, 3, 4, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 5, 6], [0, 2, 1, 4, 3, 6, 5], [0, 2, 1, 5, 6, 3, 4], [0, 2, 1, 5, 6, 4, 3], [0, 2, 1, 6, 5, 3, 4], [0, 2, 1, 6, 5, 4, 3], [1, 0, 2, 3, 4, 5, 6], [1, 0, 2, 3, 4, 6, 5], [1, 0, 2, 4, 3, 5, 6], [1, 0, 2, 4, 3, 6, 5], [1, 0, 2, 5, 6, 3, 4], [1, 0, 2, 5, 6, 4, 3], [1, 0, 2, 6, 5, 3, 4], [1, 0, 2, 6, 5, 4, 3], [1, 2, 0, 3, 4, 5, 6], [1, 2, 0, 3, 4, 6, 5], [1, 2, 0, 4, 3, 5, 6], [1, 2, 0, 4, 3, 6, 5], [1, 2, 0, 5, 6, 3, 4], [1, 2, 0, 5, 6, 4, 3], [1, 2, 0, 6, 5, 3, 4], [1, 2, 0, 6, 5, 4, 3], [2, 0, 1, 3, 4, 5, 6], [2, 0, 1, 3, 4, 6, 5], [2, 0, 1, 4, 3, 5, 6], [2, 0, 1, 4, 3, 6, 5], [2, 0, 1, 5, 6, 3, 4], [2, 0, 1, 5, 6, 4, 3], [2, 0, 1, 6, 5, 3, 4], [2, 0, 1, 6, 5, 4, 3], [2, 1, 0, 3, 4, 5, 6], [2, 1, 0, 3, 4, 6, 5], [2, 1, 0, 4, 3, 5, 6], [2, 1, 0, 4, 3, 6, 5], [2, 1, 0, 5, 6, 3, 4], [2, 1, 0, 5, 6, 4, 3], [2, 1, 0, 6, 5, 3, 4], [2, 1, 0, 6, 5, 4, 3]]
private theorem autsBOK0 : autsB0.all (isAutWord 7 1048056) = true := by decide
private def specs0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15), (2,16), (2,17), (2,18), (2,19), (2,20), (2,21), (2,22)]
private def tags0 : List Nat := [0x5eb250005a9250005eb150005e9150, 0x5e9258005e9158005eb350005a9350, 0x5ab178005e9178005a9178005e9358, 0x5ab278005e9278005a9278005eb178, 0x5ab378005e9378005a9378005eb278, 0x5ab180005e9180005a9180005eb378, 0x5ab280005e9280005a9280005eb180, 0x5ab380005e9380005a9380005eb280, 0x6b2820005328200053082005eb380, 0x4c3820006e3020005d3020005d282, 0x4c3b20004c3aa0006e32a0004c38a, 0x1884000018740000165400001324, 0x188c]
private def chunks0_0 : List Nat := [0x1801c21000841a80800702cf8871c0c471c01c82691c07db5ec3c006d9270c58cb01e696b050133cbac302ebc10c5a01, 0x400633c592a52508200420800118722a0e5351ac8001225310ac800e2ab20004f9871c065d86c1c004616618061c82c, 0x204312a0401061001070c0043040048482008101040042955]
private def tree0 : CTree := CTree.leaf 6 6 63 63 26 10 tags0 (chunks0_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check0 : checkSymTree 944204 1048056 autsM0 autsA0 autsB0 specs0 (cubeToCls []) tree0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close0 : Refutes (944204, 1048056, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs0 tree0 autsMOK0 autsAOK0 autsBOK0 check0

private def autsM1 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK1 : autsM1.all (isAutWord 8 m8Word) = true := by decide
private def autsA1 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]]
private theorem autsAOK1 : autsA1.all (isAutWord 7 944204) = true := by decide
private def autsB1 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 5, 6], [0, 2, 1, 4, 3, 5, 6], [0, 3, 4, 1, 2, 5, 6], [0, 3, 4, 2, 1, 5, 6], [0, 4, 3, 1, 2, 5, 6], [0, 4, 3, 2, 1, 5, 6], [6, 1, 2, 3, 4, 5, 0], [6, 1, 2, 4, 3, 5, 0], [6, 2, 1, 3, 4, 5, 0], [6, 2, 1, 4, 3, 5, 0], [6, 3, 4, 1, 2, 5, 0], [6, 3, 4, 2, 1, 5, 0], [6, 4, 3, 1, 2, 5, 0], [6, 4, 3, 2, 1, 5, 0]]
private theorem autsBOK1 : autsB1.all (isAutWord 7 63920) = true := by decide
private def specs1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15)]
private def tags1 : List Nat := [0x524e50005e2e50005e2d5000039063, 0x5ab350005a9350005ab25000564e50, 0x5ab258005a9258005e2f58005e2c58, 0x5ab260005a9260005ab358005a9358, 0x5a9268005a5068005ab360005a9360, 0x5e2f70005ab368005a9368005ab268, 0x5ab270005a9270005a5070005e3070, 0x5ab278005a9278005ab370005a9370, 0x5ab280005a9280005ab378005a9378, 0x62902000638820006308200043082, 0x4c38200063a82000432820003b282, 0x6398a0006218a0003a18a0005d382, 0x5d38a0004c38a0006c30a0006e20a, 0x6e2920003a1920006dd0a0006cc0a, 0x6c21a00043a1a0006dd120006cc12, 0x6dd1a0006cc1a0005d39a0004c39a, 0x6c32a0006dd220006cc220005d3a2, 0x6dd2a0006cc2a0005d3aa0004c3aa, 0x100400000ffc00000ff40006dd32, 0x1104000010240000101c00001014, 0x113c00001134000011240000110c, 0x11840000116c0000116400001154, 0x1984000018740000165400001194, 0x22240000221c0000220c00001a94, 0x2234]
private def chunks1_0 : List Nat := [0x80cc03066c00337a58bbe6600a157ccc02e66347345c0058c68b804a5cb402b5aac02d8a851465a00fa08cb40060eb04000e21687001ae06, 0x2249d0f00407ba1e00150280168204001031050100ba0c1800420a02009d7140175730052e6945e55e4f0400d9c86540337e50ac02800b17, 0x5438053523405dbc1400cb56c205821004a993a7bb18006b51631b0b00347361a00a0212287911401c102200847428a410007d04820007b9, 0x4506521800114a2300310908e9e861000b626ce4308005ca5a30237a34af851a05654aa1c711020131a5e4de962ef88804a3ab57b038059, 0x6000850200401020158a16042030200602283442ba954c1920a078906ca256af66c03000418e0c1d603000418b4e9a851a48d20d9264700, 0x418208040600810050be27084000415f]
private def tree1 : CTree := CTree.leaf 7 7 127 63 52 21 tags1 (chunks1_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check1 : checkSymTree 944204 63920 autsM1 autsA1 autsB1 specs1 (cubeToCls []) tree1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close1 : Refutes (944204, 63920, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs1 tree1 autsMOK1 autsAOK1 autsBOK1 check1

private def autsM2 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK2 : autsM2.all (isAutWord 8 m8Word) = true := by decide
private def autsA2 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 3, 4, 6, 5]]
private theorem autsAOK2 : autsA2.all (isAutWord 7 944196) = true := by decide
private def autsB2 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 5, 6], [0, 2, 1, 4, 3, 5, 6]]
private theorem autsBOK2 : autsB2.all (isAutWord 7 1041840) = true := by decide
private def specs2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private def tags2 : List Nat := [0x5e4910005e2910005e2810005e2710, 0x5eb310005e9310005eb210005e9210, 0x5e2918005e2818005e4618005e2618, 0x5eb318005e9318005eb218005e9218, 0x5e2920005e2720005e4520005e2520, 0x5e4828005e2828005e4628005e2628, 0x5eb328005e9328005eb228005e9228, 0x5eb230005e9230005e4730005e2730, 0x5eb248005e9248005eb330005e9330, 0xb90620108906201005eb348005e9348, 0x944c2010b9882010b94620108946201, 0x944e301091ca3010ad2220109ca2201, 0xba4e501094504010ad2230109ca2301, 0xba5060108a506010ad2250109ca2501, 0x8a507010ad2260109ca260109452601, 0x40ad2290109ca29010ba50701, 0x11400000034000000240000000c, 0x1640000014c0000013c00000124, 0x334000001a40000019c00000184, 0x7740000056c0000056400000554, 0x8c4000008a40000089c00000894, 0x9140000090c000008ec000008dc, 0xacc00000abc00000ab400000994, 0xbb400000b0400000af400000adc, 0xcdc00000cd400000bcc00000bc4, 0xdd400000d0c00000cfc00000ce4, 0xe0c00000df400000dec00000de4, 0xe5400000e4c00000e3c00000e24, 0xefc00000ef400000e6400000e5c]
private def chunks2_0 : List Nat := [0x30d889766480754e4e7d9b53b7dbb92e2dd8d7a3df912652701831efc8f13934e002865d6700202f6200088d23fdf1260c28a0a0081313f5, 0x5ead41f4059db4127580e00ad40a14007b11a3990d003c8321e01a3d4e5cae06fbca809aa778916dd380ea9da1222d4d9c6c600347a64d12, 0x38d8900eb3f3ce2a03a8d830a851874a70b9ef499400351a418fc8000910200ea5221856a0a8d822714287428e1df4ea55ad5ec0a1c78780, 0x38d8b001a40914562849374540751b0612b13428c3a5385ee9fb766bd231e937438f14008513b2603a8d2825c0bc18f265cc549b42445a9b, 0x2648668d3cca120103574ddaf66d280088d28ac50926e89801fbf80f01a388f003c2150800a912a0142a224407522588802cd4c9a6c5801b, 0x24180030543068122c6380a0010d060009104002d9c0080837a040045a142800e21705001028401c87920a140050d117030a001e8060088d, 0x4241000e21c0b001c1100e003be16303800e9533f1800308040c38130f5c09722871e1600402062c400100fa08001c2f31000286de1c001, 0x410316780800e21e830008083081c701000808314100070c6018004102ac0400583]
private def tree2 : CTree := CTree.leaf 7 7 127 63 60 26 tags2 (chunks2_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check2 : checkSymTree 944196 1041840 autsM2 autsA2 autsB2 specs2 (cubeToCls []) tree2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close2 : Refutes (944196, 1041840, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs2 tree2 autsMOK2 autsAOK2 autsBOK2 check2

private def autsM3 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK3 : autsM3.all (isAutWord 8 m8Word) = true := by decide
private def autsA3 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]]
private theorem autsAOK3 : autsA3.all (isAutWord 7 944204) = true := by decide
private def autsB3 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 3, 2, 4, 5, 6], [0, 2, 1, 4, 3, 5, 6], [0, 2, 4, 1, 3, 5, 6], [0, 3, 1, 4, 2, 5, 6], [0, 3, 4, 1, 2, 5, 6], [0, 4, 2, 3, 1, 5, 6], [0, 4, 3, 2, 1, 5, 6], [1, 0, 2, 3, 5, 4, 6], [1, 0, 3, 2, 5, 4, 6], [1, 2, 0, 5, 3, 4, 6], [1, 2, 5, 0, 3, 4, 6], [1, 3, 0, 5, 2, 4, 6], [1, 3, 5, 0, 2, 4, 6], [1, 5, 2, 3, 0, 4, 6], [1, 5, 3, 2, 0, 4, 6], [2, 0, 1, 4, 5, 3, 6], [2, 0, 4, 1, 5, 3, 6], [2, 1, 0, 5, 4, 3, 6], [2, 1, 5, 0, 4, 3, 6], [2, 4, 0, 5, 1, 3, 6], [2, 4, 5, 0, 1, 3, 6], [2, 5, 1, 4, 0, 3, 6], [2, 5, 4, 1, 0, 3, 6], [3, 0, 1, 4, 5, 2, 6], [3, 0, 4, 1, 5, 2, 6], [3, 1, 0, 5, 4, 2, 6], [3, 1, 5, 0, 4, 2, 6], [3, 4, 0, 5, 1, 2, 6], [3, 4, 5, 0, 1, 2, 6], [3, 5, 1, 4, 0, 2, 6], [3, 5, 4, 1, 0, 2, 6], [4, 0, 2, 3, 5, 1, 6], [4, 0, 3, 2, 5, 1, 6], [4, 2, 0, 5, 3, 1, 6], [4, 2, 5, 0, 3, 1, 6], [4, 3, 0, 5, 2, 1, 6], [4, 3, 5, 0, 2, 1, 6], [4, 5, 2, 3, 0, 1, 6], [4, 5, 3, 2, 0, 1, 6], [5, 1, 2, 3, 4, 0, 6], [5, 1, 3, 2, 4, 0, 6], [5, 2, 1, 4, 3, 0, 6], [5, 2, 4, 1, 3, 0, 6], [5, 3, 1, 4, 2, 0, 6], [5, 3, 4, 1, 2, 0, 6], [5, 4, 2, 3, 1, 0, 6], [5, 4, 3, 2, 1, 0, 6]]
private theorem autsBOK3 : autsB3.all (isAutWord 7 2065568) = true := by decide
private def specs3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15), (2,16), (2,17), (2,18), (2,19), (2,20), (2,21), (2,22)]
private def tags3 : List Nat := [0x5e5060005e3060005e9350005eb250, 0x5e9378005eb278005ed178005e9360, 0x6a902005e9380005eb280005ed180, 0x4c392000543820004c3820006b282, 0x5cbaa000543aa0004c3aa00054392, 0x65caa0006542a00064c2a0005d3aa, 0x5cbb2000543b20004c3b200065d2a, 0x18740006543200064c320005d3b2, 0x1a94]
private def chunks3_0 : List Nat := [0x10820070820021924c808059720200134c08a10914304041114501c74b24008969b2c201e7cb08006138f081020041, 0x430980401012010030991000c11830020430c0515203]
private def tree3 : CTree := CTree.leaf 6 6 63 63 17 9 tags3 (chunks3_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check3 : checkSymTree 944204 2065568 autsM3 autsA3 autsB3 specs3 (cubeToCls []) tree3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close3 : Refutes (944204, 2065568, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs3 tree3 autsMOK3 autsAOK3 autsBOK3 check3

private def autsM4 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK4 : autsM4.all (isAutWord 8 m8Word) = true := by decide
private def autsA4 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 3, 4, 6, 5]]
private theorem autsAOK4 : autsA4.all (isAutWord 7 944196) = true := by decide
private def autsB4 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 3, 2, 4, 5, 6], [0, 2, 1, 4, 3, 5, 6], [0, 2, 4, 1, 3, 5, 6], [0, 3, 1, 4, 2, 5, 6], [0, 3, 4, 1, 2, 5, 6], [0, 4, 2, 3, 1, 5, 6], [0, 4, 3, 2, 1, 5, 6], [1, 0, 2, 3, 5, 4, 6], [1, 0, 3, 2, 5, 4, 6], [1, 2, 0, 5, 3, 4, 6], [1, 2, 5, 0, 3, 4, 6], [1, 3, 0, 5, 2, 4, 6], [1, 3, 5, 0, 2, 4, 6], [1, 5, 2, 3, 0, 4, 6], [1, 5, 3, 2, 0, 4, 6], [2, 0, 1, 4, 5, 3, 6], [2, 0, 4, 1, 5, 3, 6], [2, 1, 0, 5, 4, 3, 6], [2, 1, 5, 0, 4, 3, 6], [2, 4, 0, 5, 1, 3, 6], [2, 4, 5, 0, 1, 3, 6], [2, 5, 1, 4, 0, 3, 6], [2, 5, 4, 1, 0, 3, 6], [3, 0, 1, 4, 5, 2, 6], [3, 0, 4, 1, 5, 2, 6], [3, 1, 0, 5, 4, 2, 6], [3, 1, 5, 0, 4, 2, 6], [3, 4, 0, 5, 1, 2, 6], [3, 4, 5, 0, 1, 2, 6], [3, 5, 1, 4, 0, 2, 6], [3, 5, 4, 1, 0, 2, 6], [4, 0, 2, 3, 5, 1, 6], [4, 0, 3, 2, 5, 1, 6], [4, 2, 0, 5, 3, 1, 6], [4, 2, 5, 0, 3, 1, 6], [4, 3, 0, 5, 2, 1, 6], [4, 3, 5, 0, 2, 1, 6], [4, 5, 2, 3, 0, 1, 6], [4, 5, 3, 2, 0, 1, 6], [5, 1, 2, 3, 4, 0, 6], [5, 1, 3, 2, 4, 0, 6], [5, 2, 1, 4, 3, 0, 6], [5, 2, 4, 1, 3, 0, 6], [5, 3, 1, 4, 2, 0, 6], [5, 3, 4, 1, 2, 0, 6], [5, 4, 2, 3, 1, 0, 6], [5, 4, 3, 2, 1, 0, 6]]
private theorem autsBOK4 : autsB4.all (isAutWord 7 2065568) = true := by decide
private def specs4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15), (2,16), (2,17), (2,18), (2,19), (2,20), (2,21), (2,22), (2,23), (2,24)]
private def tags4 : List Nat := [0x5eb278005ed178005e9350005eb250, 0x5e9380005eb280005ed180005e9378, 0x4c3aa000543820004c3820006b282, 0x64c2a0005d3aa0005cbaa000543aa, 0x4c3b200065d2a00065caa0006542a, 0x64c320005d3b20005cbb2000543b2, 0x165400065d3200065cb200065432, 0x1874]
private def chunks4_0 : List Nat := [0x1010210047c50c206ac61006148401ea96208381081831806d24a6518183844ad0388c695807b8ae, 0x820982018b6200c572006138c020e6a618022]
private def tree4 : CTree := CTree.leaf 5 5 31 63 17 6 tags4 (chunks4_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check4 : checkSymTree 944196 2065568 autsM4 autsA4 autsB4 specs4 (cubeToCls []) tree4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close4 : Refutes (944196, 2065568, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs4 tree4 autsMOK4 autsAOK4 autsBOK4 check4

private def autsM5 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK5 : autsM5.all (isAutWord 8 m8Word) = true := by decide
private def autsA5 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]]
private theorem autsAOK5 : autsA5.all (isAutWord 7 944204) = true := by decide
private def autsB5 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 1, 3, 2, 4, 5, 6], [0, 1, 3, 4, 2, 5, 6], [0, 1, 4, 2, 3, 5, 6], [0, 1, 4, 3, 2, 5, 6], [0, 5, 2, 3, 4, 1, 6], [0, 5, 2, 4, 3, 1, 6], [0, 5, 3, 2, 4, 1, 6], [0, 5, 3, 4, 2, 1, 6], [0, 5, 4, 2, 3, 1, 6], [0, 5, 4, 3, 2, 1, 6]]
private theorem autsBOK5 : autsB5.all (isAutWord 7 1149728) = true := by decide
private def specs5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11)]
private def tags5 : List Nat := [0x5ed250005e2e50005a4d50005e2d50, 0x5ed258005e2f58005e2c5800569350, 0x5e2f68005e5060005e306000569358, 0x5e2f7000569368005ed268005e3068, 0x569370005ed270005e3070005e4f70, 0x569380005ed28000569378005ed278, 0x6b282000432820006a90200042902, 0x5438a0004c38a0006a18a0004c382, 0x65b8a0006538a00064b8a0005c38a, 0x5439a0004c39a0006a1920003a192, 0x65b9a0006539a00064b9a0005c39a, 0x4c3aa00065ba2000653a200064ba2, 0x653aa00064baa0005c3aa000543aa, 0x5c3b2000543b20004c3b200065baa, 0xff400065bb2000653b200064bb2, 0x1104000010240000101c00001004, 0x1874000016540000143400001214]
private def chunks5_0 : List Nat := [0x107c005087540378a400504753837af9f9328a002f5ab8a14009d4291e9c044850c7aa4e0810088b1482860222b500a1008810200850c285, 0x308403c1a4851e802068010244800a10ea93e81000029c78e400158f1e0152c1e3c0263c2049f001a089007d089468040800910884200fa2, 0x70d0d1a003bc1840f07001c40700c050a00c5916140101c3424480123538f1c78b8a24944804260b970035097303403974ecc1800d9bb8, 0x2c0c0090254100140538f1c7c1107af8a3f26040014e3c71f5008d993868582001453c0e342193674083020090b3804f0880180804c68092, 0x101017e04009020c881000938200101057c1000404f42800424382000818920100033e0c0200210695180c1804e3c704000818200cda35]
private def tree5 : CTree := CTree.leaf 7 7 127 63 49 13 tags5 (chunks5_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check5 : checkSymTree 944204 1149728 autsM5 autsA5 autsB5 specs5 (cubeToCls []) tree5 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close5 : Refutes (944204, 1149728, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs5 tree5 autsMOK5 autsAOK5 autsBOK5 check5

private def autsM6 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK6 : autsM6.all (isAutWord 8 m8Word) = true := by decide
private def autsA6 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 3, 4, 6, 5]]
private theorem autsAOK6 : autsA6.all (isAutWord 7 944196) = true := by decide
private def autsB6 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 1, 3, 2, 4, 5, 6], [0, 1, 3, 4, 2, 5, 6], [0, 1, 4, 2, 3, 5, 6], [0, 1, 4, 3, 2, 5, 6], [0, 5, 2, 3, 4, 1, 6], [0, 5, 2, 4, 3, 1, 6], [0, 5, 3, 2, 4, 1, 6], [0, 5, 3, 4, 2, 1, 6], [0, 5, 4, 2, 3, 1, 6], [0, 5, 4, 3, 2, 1, 6]]
private theorem autsBOK6 : autsB6.all (isAutWord 7 1149728) = true := by decide
private def specs6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11)]
private def tags6 : List Nat := [0x5ed210005e2910005e2810005e2710, 0x5e2818005e4618005e261800569310, 0x5e252000569318005ed218005e2918, 0x5e2828005e2628005e2920005e2720, 0x5ed230005e273000569328005ed228, 0x5ed24800569338005ed23800569330, 0xb9462010b9062010890620100569348, 0xaca22010a4a220109ca22010b988201, 0x9ca23010b5622010b5222010b4e2201, 0xb5223010b4e23010aca23010a4a2301, 0xa4a250109ca25010ba4e5010b562301, 0xb5625010b5225010b4e25010aca2501, 0xaca26010a4a260109ca26010ba50601, 0xba507010b5626010b5226010b4e2601, 0xb4e27010aca27010a4a270109ca2701, 0xa4a290109ca29010b5627010b522701, 0xb5629010b5229010b4e29010aca2901, 0x554000003340000011400000004, 0x994000007740000056c00000564, 0xcd400000bcc00000bc400000bb4, 0xd0c00000cfc00000ce400000cdc, 0xdd4]
private def chunks6_0 : List Nat := [0x1509e0810018087d0050a011230a6000e30647003039f98002520a162402750a458b00912a616900097e64c09010a1c4326403f8104cbf, 0x5cbd81212015ac5a482800314d040004202011e5cc02086933a040039b2153820080039b3008270040090b1471b0954183002631a1c6c205, 0xa080100a24885002120b141800208067500e7064fa21a91da63655492100241628600080870c36747929e1d20700c99b42a480051244700, 0x606701001038300101050400103700800206a820006101310c201002620b091001cba765c48078f5f1710009140c180356cdca86000831c, 0x2]
private def tree6 : CTree := CTree.leaf 7 7 127 63 39 18 tags6 (chunks6_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check6 : checkSymTree 944196 1149728 autsM6 autsA6 autsB6 specs6 (cubeToCls []) tree6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close6 : Refutes (944196, 1149728, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs6 tree6 autsMOK6 autsAOK6 autsBOK6 check6

private def autsM7 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK7 : autsM7.all (isAutWord 8 m8Word) = true := by decide
private def autsA7 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 3, 4, 6, 5]]
private theorem autsAOK7 : autsA7.all (isAutWord 7 944196) = true := by decide
private def autsB7 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 5, 6], [0, 2, 1, 4, 3, 5, 6]]
private theorem autsBOK7 : autsB7.all (isAutWord 7 2090416) = true := by decide
private def specs7 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private def tags7 : List Nat := [0x5eb350005eb250005ed1500003e24b, 0x5aaf58005a8f58005aac58005ed550, 0x5a9060005e7060005e5060005e3060, 0x5eb260005e9260005ed160005ab060, 0x5ed560005ed460005eb360005e9360, 0x5a8f68005e6f68005e4f68005e2f68, 0x5e9268005ab068005a9068005aaf68, 0x5ed178005eb368005e9368005eb268, 0x5eb378005e9378005eb278005e9278, 0x5e9280005ed180005ed578005ed478, 0x5ed480005eb380005e9380005eb280, 0x530820006188200051882005ed580, 0x59902000519020005d08200063082, 0x5a902000529020006990200061902, 0x5d1820005d1020006a90200062902, 0x6b282000632820005b28200053282, 0x64c020005d3820005d3020005d282, 0x4c39a00064c120005d3920005d292, 0x5d3b200064c2a0005d3aa0005d39a, 0x111c000011140000110400064c32, 0x113400001124]
private def chunks7_0 : List Nat := [0x32f0c1a7a34033073a18208143311a31a86000c2059d0c1326eccc397e34d35660214e6a017b50cc80500a140329c1404e9e100050612203, 0x96140214696584000e70486141060e229397f44630040020570d04195e2004e761c0039d0c1040ac83391b05f185cf039b62180040a217b1, 0x945641c3b243000814307072c436183628f0600a108e3c00c2514680223c9c718002849454b483c7e48800102a0941c04e08160860091126, 0x7434610151a68956aa60a009d62d983400708384000a1a3070010606001038500081ba08001040a0c30c0f141801e483806ce8306005c205, 0x60414c020038404241000209481000412806000839a040021a0c00207001000208185020203a16140080a2830102001031428040]
private def tree7 : CTree := CTree.leaf 7 7 127 63 44 18 tags7 (chunks7_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check7 : checkSymTree 944196 2090416 autsM7 autsA7 autsB7 specs7 (cubeToCls []) tree7 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close7 : Refutes (944196, 2090416, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs7 tree7 autsMOK7 autsAOK7 autsBOK7 check7

private def autsM8 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK8 : autsM8.all (isAutWord 8 m8Word) = true := by decide
private def autsA8 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 3, 4, 6, 5]]
private theorem autsAOK8 : autsA8.all (isAutWord 7 944196) = true := by decide
private def autsB8 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 5, 2, 3, 4, 1, 6], [0, 5, 2, 4, 3, 1, 6]]
private theorem autsBOK8 : autsB8.all (isAutWord 7 1280800) = true := by decide
private def specs8 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private def tags8 : List Nat := [0x5e2910005e2810005e27101805c38b, 0x5e261800569310005ed210005a4910, 0x569318005ed218005e2918005e2818, 0x5e4828005e2920005e2720005e2520, 0x569330005ed23000569328005ed228, 0xb9462010b9062010890620100569348, 0xaca22010a4a220109ca22010b988201, 0x9ca23010b5622010b5222010b4e2201, 0xb5223010b4e23010aca23010a4a2301, 0xa4a250109ca25010ba4e5010b562301, 0xb5625010b5225010b4e25010aca2501, 0xaca26010a4a260109ca26010ba50601, 0x8a507010b5626010b5226010b4e2601, 0xaca28010a4a280109ca28010ba50701, 0xb4e29010aca29010a4a290109ca2901, 0xc000000040b5629010b522901, 0x554000003340000003400000024, 0x89c000008940000056c00000564, 0xbb4000009ac000009a400000994, 0xc0400000bec00000bd400000bc4, 0xdd400000c14]
private def chunks8_0 : List Nat := [0xa95ac241802750a490400fe196060011a0e181000b26604040da820149e1a2a143850074f1f0e1c03974eca950068d9c0e6803c7af8abc, 0x9f40a8007124d21a387a6240060b0704600160e00c001c28b1428007162c01216305804a8d20c18010214430900045cc060e0018d0844306, 0x6050180022c3880400082320400a0e0c60b24180a6103a14a9604005063d695123421022d9bb854ad60102001925a9848e9135a468f3a2d1, 0x6100940200082640400104cc2000209883000c0930200103060172f]
private def tree8 : CTree := CTree.leaf 7 7 127 63 32 17 tags8 (chunks8_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check8 : checkSymTree 944196 1280800 autsM8 autsA8 autsB8 specs8 (cubeToCls []) tree8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close8 : Refutes (944196, 1280800, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs8 tree8 autsMOK8 autsAOK8 autsBOK8 check8

private def autsM9 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK9 : autsM9.all (isAutWord 8 m8Word) = true := by decide
private def autsA9 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 3, 4, 6, 5]]
private theorem autsAOK9 : autsA9.all (isAutWord 7 944196) = true := by decide
private def autsB9 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 5, 4, 6], [0, 1, 3, 2, 4, 5, 6], [0, 1, 3, 2, 5, 4, 6]]
private theorem autsBOK9 : autsB9.all (isAutWord 7 1686432) = true := by decide
private def specs9 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private def tags9 : List Nat := [0x5eb210005e2910005e2810005e2710, 0x5e2618005a931000569310005ed210, 0x569318005ed218005eb218005e2918, 0x5e2920005e2720005e2520005a9318, 0x569328005ed228005eb228005e2628, 0x5ed230005eb230005e2730005a9328, 0x5ed238005eb238005a933000569330, 0x5ed248005eb248005a933800569338, 0xb90620108906201005a934800569348, 0xa4a220109ca22010b98820108946201, 0xb5623010a4a230109ca23010b562201, 0xb5625010a4a250109ca25010ba4e501, 0xba507010b5626010a4a260109ca2601, 0x9ca29010b5627010a4a270109ca2701, 0x114000000040b5629010a4a2901, 0x1640000014c0000013c00000124, 0x994000005540000033400000174, 0xbb4]
private def chunks9_0 : List Nat := [0x5a1c026480840778592ad2208041888d2bd7d01f87000999762c8c8200618b234080460d1228104d00804ea030752180040aa62450209a46, 0x70e50a2741c0013e81d02000410100083881eb4702003889226c07005cbca15604400f226ce371e01ab63a79b9100ed1880004142871070f, 0x605504000818a06001015808003022d52b1a080030404481000c2240600202024020077091840004103081818004041840aa4200041c100, 0x10082180400302ac080]
private def tree9 : CTree := CTree.leaf 7 7 127 63 30 10 tags9 (chunks9_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check9 : checkSymTree 944196 1686432 autsM9 autsA9 autsB9 specs9 (cubeToCls []) tree9 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close9 : Refutes (944196, 1686432, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs9 tree9 autsMOK9 autsAOK9 autsBOK9 check9

private def autsM10 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK10 : autsM10.all (isAutWord 8 m8Word) = true := by decide
private def autsA10 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]]
private theorem autsAOK10 : autsA10.all (isAutWord 7 944204) = true := by decide
private def autsB10 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 5, 6], [0, 2, 1, 4, 3, 5, 6], [0, 3, 4, 1, 2, 5, 6], [0, 3, 4, 2, 1, 5, 6], [0, 4, 3, 1, 2, 5, 6], [0, 4, 3, 2, 1, 5, 6]]
private theorem autsBOK10 : autsB10.all (isAutWord 7 1112496) = true := by decide
private def specs10 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private def tags10 : List Nat := [0x5a9350005ab250005ece50005ecd50, 0x5a9258005ecf58005ecc58005ab350, 0x5ed060005ab358005a9358005ab258, 0x5ab360005a9360005ab260005a9260, 0x5a9368005ab268005a9268005ecf68, 0x5ab270005a9270005ecf70005ab368, 0x5ab278005a9278005ab370005a9370, 0x5ab280005a9280005ab378005a9378, 0x6328200062902005ab380005a9380, 0x6cc0a0006218a0006dd020006cc02, 0x6dd120006cc12000621920006dd0a, 0x6dd220006cc220006dd1a0006cc1a, 0x6dd320006cc320006dd2a0006cc2a, 0x1984]
private def chunks10_0 : List Nat := [0x1c01de7312404471c01c81c0209a0800a2e9240209a480119d3591013bd76304c0699c13011491014b524ee480515b94, 0xb0902b24e240aec34901308201204100790928700a81fd0a033862d0a00792324cace36c2408e43d032c2401c9c9b771, 0xc20660400871020021c50c0042942007082003d42007042181027206a8600624600940f]
private def tree10 : CTree := CTree.leaf 6 6 63 63 32 9 tags10 (chunks10_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check10 : checkSymTree 944204 1112496 autsM10 autsA10 autsB10 specs10 (cubeToCls []) tree10 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close10 : Refutes (944204, 1112496, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs10 tree10 autsMOK10 autsAOK10 autsBOK10 check10

private def autsM11 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK11 : autsM11.all (isAutWord 8 m8Word) = true := by decide
private def autsA11 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]]
private theorem autsAOK11 : autsA11.all (isAutWord 7 944204) = true := by decide
private def autsB11 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 5, 2, 3, 4, 1, 6], [0, 5, 2, 4, 3, 1, 6]]
private theorem autsBOK11 : autsB11.all (isAutWord 7 1280800) = true := by decide
private def specs11 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3)]
private def tags11 : List Nat := [0x5ed250005e2e50005a4d50005e2d50, 0x5ed258005e2f58005e2c5800569350, 0x5ed268005a5068005e306800569358, 0x569370005ed270005e307000569368, 0x569380005ed28000569378005ed278, 0x4c3820006b2820006a9020006b082, 0x4c38a0006a18a0005c38200054382, 0x6538a00064b8a0005c38a0005438a, 0x5439a0004c39a0006a19200065b8a, 0x65b9a0006539a00064b9a0005c39a, 0x4c3aa00065ba2000653a200064ba2, 0x653aa00064baa0005c3aa000543aa, 0x5c3b2000543b20004c3b200065baa, 0xff400065bb2000653b200064bb2, 0x1104000010240000101c00001004, 0x1434]
private def chunks11_0 : List Nat := [0x440619685140f493420809e898d3408e494d240f061801c94521c0c2fc52480b2db922407c920801c75e24901f82125f, 0x10400934230544b5c3e50e8fec20175481d700b24ee7aecf40b029aab41000d2522d42c0d76dd4500cb3d144806e2206, 0x4a0800d10c00430c00ce4944c3002e030060810405c417804304055b0410081860071891800962490041780c188903d, 0xc20530400920800940c00c2]
private def tree11 : CTree := CTree.leaf 6 6 63 63 35 14 tags11 (chunks11_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check11 : checkSymTree 944204 1280800 autsM11 autsA11 autsB11 specs11 (cubeToCls []) tree11 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close11 : Refutes (944204, 1280800, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs11 tree11 autsMOK11 autsAOK11 autsBOK11 check11

private def autsM12 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK12 : autsM12.all (isAutWord 8 m8Word) = true := by decide
private def autsA12 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]]
private theorem autsAOK12 : autsA12.all (isAutWord 7 944204) = true := by decide
private def autsB12 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 5, 6], [0, 2, 1, 4, 3, 5, 6]]
private theorem autsBOK12 : autsB12.all (isAutWord 7 2090416) = true := by decide
private def specs12 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3)]
private def tags12 : List Nat := [0x5e2e50005e6d50005e2d500003b24b, 0x5eb350005e9350005ed150005e6e50, 0x5e9358005eb258005e9258005e2f58, 0x5e9260005ed160005e3060005eb358, 0x5ed460005eb360005e9360005eb260, 0x5e9270005eb268005e9268005ed560, 0x5eb278005e9278005ed178005eb270, 0x5ed180005ed578005eb378005e9378, 0x5eb380005e9380005eb280005e9280, 0x6a9020006b082005ed580005ed480, 0x5d3820004c3820006b2820005d102, 0x6a1920005d38a0004c38a00064c02, 0x5d39a0004c39a00064c120005d392, 0x4c3aa0005d32a0005d3a20004c3a2, 0x5d3b20004c3b200064c2a0005d3aa, 0x143400064c32]
private def chunks12_0 : List Nat := [0x61c8b030b35420175b45403d5c924d45004115150061c8a5400f515c4f03eb6b1860208a4f60020863f65020966f20, 0x1000430c07de73a0c00a8a83381411c41002a2a0ce3f2493041003ee18bc0c08e4f0300608200722c502c05135658d82, 0x205b0800817430020f908010204908008410012e2cabc400c36f1001029c202580410004313715b100e3a68501d7b7, 0x3081141]
private def tree12 : CTree := CTree.leaf 6 6 63 63 31 12 tags12 (chunks12_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check12 : checkSymTree 944204 2090416 autsM12 autsA12 autsB12 specs12 (cubeToCls []) tree12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close12 : Refutes (944204, 2090416, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs12 tree12 autsMOK12 autsAOK12 autsBOK12 check12

private def autsM13 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK13 : autsM13.all (isAutWord 8 m8Word) = true := by decide
private def autsA13 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]]
private theorem autsAOK13 : autsA13.all (isAutWord 7 944204) = true := by decide
private def autsB13 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 3, 4, 1, 2, 5, 6]]
private theorem autsBOK13 : autsB13.all (isAutWord 7 1037744) = true := by decide
private def specs13 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private def tags13 : List Nat := [0x5e9350005e9250005e2e50005e2d50, 0x5eb258005e9258005e2c58005eb350, 0x5e5060005e3060005eb358005e9358, 0x5e9360005eb260005e9260005e7060, 0x5e9268005e3068005e2f68005eb360, 0x5e2f70005eb368005e9368005eb268, 0x5e9278005eb270005e9270005e3070, 0x5e9280005eb378005e9378005eb278, 0x6a902005eb380005e9380005eb280, 0x6a18a0005d3820004c3820006b282, 0x4c3920006a1920005d38a0004c38a, 0x5d39a0004c39a00043a1a0005d392, 0x4c3b20005d3aa0004c3aa0005d3a2, 0x101c0000100400000ff40005d3b2, 0x13240000110400001024]
private def chunks13_0 : List Nat := [0x29a8a180e861000c4501040055c0100304414402fc171400c15af1000e61059c303b0c302e6dac76036deee6e038df7, 0x8041136dd0b18030e3ed2f48a3d430348a3d42003044081002b9a1820036c2c4602ba041001061001881ea180a46246, 0x641801031921400c4554c04003bc55840031030360c70c06061c019c773180c9e7f3180076964642821d430020c62ec, 0x5081d410011034c1002061080081805006042080141941005]
private def tree13 : CTree := CTree.leaf 6 6 63 63 39 9 tags13 (chunks13_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check13 : checkSymTree 944204 1037744 autsM13 autsA13 autsB13 specs13 (cubeToCls []) tree13 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close13 : Refutes (944204, 1037744, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs13 tree13 autsMOK13 autsAOK13 autsBOK13 check13

private def autsM14 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK14 : autsM14.all (isAutWord 8 m8Word) = true := by decide
private def autsA14 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 3, 4, 6, 5]]
private theorem autsAOK14 : autsA14.all (isAutWord 7 944196) = true := by decide
private def autsB14 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 3, 4, 1, 2, 5, 6]]
private theorem autsBOK14 : autsB14.all (isAutWord 7 1037744) = true := by decide
private def specs14 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private def tags14 : List Nat := [0x5e9210005e2910005e2810005e2710, 0x5e2618005eb310005e9310005eb210, 0x5e9218005e4918005e2918005e2818, 0x5e2520005eb318005e9318005eb218, 0x5eb228005e9228005e4920005e2920, 0x5eb230005e9230005eb328005e9328, 0x5eb240005e9240005eb330005e9330, 0x5eb248005e9248005eb340005e9340, 0x910620108906201005eb348005e9348, 0x9ca22010b9882010b9462010b906201, 0x9ca25010ad2230109ca23010ad22201, 0xad2260109ca26010ba506010ad22501, 0x9ca29010ad2280109ca28010ba50701, 0x99400000334000000040ad22901, 0xcd400000bb400000abc00000ab4, 0xdf400000de400000dd400000cdc, 0xe5c00000e3c00000e2400000e0c, 0xe64]
private def chunks14_0 : List Nat := [0x561402a083820054ac78400041254c401ac284d68300080a54c40a965a0c0366e8c100020808004102a904014060ea410070edf01040d881, 0x7af9cbc12909344289a82000853f81061438914fa06a24002222da2144d43800a0c3060024306001991b38cc3003a79986000c285001060d, 0x10082600400302600800604b84000c12f060010134c0c83000428310080010c0d3ae04040020e4423a]
private def tree14 : CTree := CTree.leaf 7 7 127 63 25 16 tags14 (chunks14_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check14 : checkSymTree 944196 1037744 autsM14 autsA14 autsB14 specs14 (cubeToCls []) tree14 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close14 : Refutes (944196, 1037744, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs14 tree14 autsMOK14 autsAOK14 autsBOK14 check14

private def keys : List Key := [(944204, 1048056, []), (944204, 63920, []), (944196, 1041840, []), (944204, 2065568, []), (944196, 2065568, []), (944204, 1149728, []), (944196, 1149728, []), (944196, 2090416, []), (944196, 1280800, []), (944196, 1686432, []), (944204, 1112496, []), (944204, 1280800, []), (944204, 2090416, []), (944204, 1037744, []), (944196, 1037744, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem closes : Batch keys := batch_cons close0 (batch_cons close1 (batch_cons close2 (batch_cons close3 (batch_cons close4 (batch_cons close5 (batch_cons close6 (batch_cons close7 (batch_cons close8 (batch_cons close9 (batch_cons close10 (batch_cons close11 (batch_cons close12 (batch_cons close13 (batch_cons close14 (empty_batch)))))))))))))))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H4 := OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4.closes
