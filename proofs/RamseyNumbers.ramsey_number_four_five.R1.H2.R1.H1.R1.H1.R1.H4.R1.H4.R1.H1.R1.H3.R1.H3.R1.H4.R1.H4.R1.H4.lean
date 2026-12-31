import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4
open private Key Refutes Batch batch_cons empty_batch checkSymTree cubeToCls
  CTree CTree.leaf isAutWord m8Word refuteSubtree_sound from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1
open Finset SimpleGraph

private def autsM0 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK0 : autsM0.all (isAutWord 8 m8Word) = true := by decide
private def autsA0 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]]
private theorem autsAOK0 : autsA0.all (isAutWord 7 944204) = true := by decide
private def autsB0 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 5, 6], [0, 2, 1, 4, 3, 5, 6], [0, 3, 4, 1, 2, 5, 6], [0, 3, 4, 2, 1, 5, 6], [0, 4, 3, 1, 2, 5, 6], [0, 4, 3, 2, 1, 5, 6], [5, 1, 2, 3, 4, 0, 6], [5, 1, 2, 4, 3, 0, 6], [5, 2, 1, 3, 4, 0, 6], [5, 2, 1, 4, 3, 0, 6], [5, 3, 4, 1, 2, 0, 6], [5, 3, 4, 2, 1, 0, 6], [5, 4, 3, 1, 2, 0, 6], [5, 4, 3, 2, 1, 0, 6]]
private theorem autsBOK0 : autsB0.all (isAutWord 7 2065840) = true := by decide
private def specs0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15)]
private def tags0 : List Nat := [0x5ed178005eb350005eb250005ed150, 0x5eb378005e9378005eb278005e9278, 0x5e9380005eb280005e9280005ed180, 0x5d3820004c3820006b282005eb380, 0x5d3aa0004c3aa00065d0200064c02, 0x5d3b20004c3b200065d2a00064c2a, 0x19840000132400065d3200064c32]
private def chunks0_0 : List Nat := [0xc32ea1016db88040b8201147178420dc2412805c1026420086b14f520264322a6076674526029a9d, 0x81164201858100c2a20062d0c0112db9180414880110802]
private def tree0 : CTree := CTree.leaf 5 5 31 63 18 6 tags0 (chunks0_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check0 : checkSymTree 944204 2065840 autsM0 autsA0 autsB0 specs0 (cubeToCls []) tree0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close0 : Refutes (944204, 2065840, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs0 tree0 autsMOK0 autsAOK0 autsBOK0 check0

private def autsM1 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK1 : autsM1.all (isAutWord 8 m8Word) = true := by decide
private def autsA1 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]]
private theorem autsAOK1 : autsA1.all (isAutWord 7 944204) = true := by decide
private def autsB1 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 3, 4, 5, 6]]
private theorem autsBOK1 : autsB1.all (isAutWord 7 2082224) = true := by decide
private def specs1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private def tags1 : List Nat := [0x5e2e50005e6d50005e4d50005e2d50, 0x5eb350005e9350005e6e50005e4e50, 0x5eb258005e9258005ed158005e2c58, 0x5e3068005ed558005eb358005e9358, 0x5e9368005eb268005e9268005ed168, 0x5ed170005e3070005ed568005eb368, 0x5eb370005e9370005eb270005e9270, 0x5e9380005eb280005e9280005ed570, 0x5d3820004c3820006b082005eb380, 0x4c38a0006520a0006518a0006a18a, 0x4c39a0006a19200064c0a0005d38a, 0x5d3a20004c3a200064c1a0005d39a, 0x11040005d3b20004c3b200064c22, 0x1324]
private def chunks1_0 : List Nat := [0x44e98d2ea2403944ae440456b544ac3806cd3a92b426b6589c900c2b426aacb66761b018770600a0b3293006d9bf1619, 0x191040096048855f071ac44005c9e7f3140821cc5019606c5a1701231c8904019730106d6318024a2403ca32934a009, 0x101040515b410f58c1005102080453b410a31c890200526214010a15014028bb4a00444b0041954ee28010e180109944, 0x2046b81005]
private def tree1 : CTree := CTree.leaf 6 6 63 63 28 12 tags1 (chunks1_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check1 : checkSymTree 944204 2082224 autsM1 autsA1 autsB1 specs1 (cubeToCls []) tree1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close1 : Refutes (944204, 2082224, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs1 tree1 autsMOK1 autsAOK1 autsBOK1 check1

private def autsM2 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK2 : autsM2.all (isAutWord 8 m8Word) = true := by decide
private def autsA2 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 3, 4, 6, 5]]
private theorem autsAOK2 : autsA2.all (isAutWord 7 944196) = true := by decide
private def autsB2 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 5, 6], [0, 2, 1, 4, 3, 5, 6], [0, 3, 4, 1, 2, 5, 6], [0, 3, 4, 2, 1, 5, 6], [0, 4, 3, 1, 2, 5, 6], [0, 4, 3, 2, 1, 5, 6], [5, 1, 2, 3, 4, 0, 6], [5, 1, 2, 4, 3, 0, 6], [5, 2, 1, 3, 4, 0, 6], [5, 2, 1, 4, 3, 0, 6], [5, 3, 4, 1, 2, 0, 6], [5, 3, 4, 2, 1, 0, 6], [5, 4, 3, 1, 2, 0, 6], [5, 4, 3, 2, 1, 0, 6]]
private theorem autsBOK2 : autsB2.all (isAutWord 7 2065840) = true := by decide
private def specs2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15)]
private def tags2 : List Nat := [0x5eb350005eb250005ed1500003a04b, 0x5e9378005eb278005e9278005ed178, 0x5eb280005e9280005ed180005eb378, 0x4c3820006b282005eb380005e9380, 0x5d3aa0004c3aa00064c020005d382, 0x5d3b20004c3b200065d2a00064c2a, 0x17640000110400065d3200064c32]
private def chunks2_0 : List Nat := [0x6dd62031d7100a1784030925010403d86220807c18265280a8a98f628265426c8076684d26031e9d, 0x1022c84030b4201856400c5a1802263b230044a1002210058]
private def tree2 : CTree := CTree.leaf 5 5 31 63 18 6 tags2 (chunks2_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check2 : checkSymTree 944196 2065840 autsM2 autsA2 autsB2 specs2 (cubeToCls []) tree2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close2 : Refutes (944196, 2065840, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs2 tree2 autsMOK2 autsAOK2 autsBOK2 check2

private def autsM3 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK3 : autsM3.all (isAutWord 8 m8Word) = true := by decide
private def autsA3 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 3, 4, 6, 5]]
private theorem autsAOK3 : autsA3.all (isAutWord 7 944196) = true := by decide
private def autsB3 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 3, 2, 4, 5, 6]]
private theorem autsBOK3 : autsB3.all (isAutWord 7 1045664) = true := by decide
private def specs3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private def tags3 : List Nat := [0x5eb210005e2810005e6710005e4710, 0x5eb218005e2818005e2618005e9310, 0x5e2828005e2628005e2920005e9318, 0x5eb230005e2730005e9328005eb228, 0x5eb248005e9340005eb240005e9330, 0x9ca22010b94620108906201005e9348, 0xb9ca3010ad222010ace22010a4a2201, 0xad223010ace23010a4a230109ca2301, 0xace25010a4a250109ca25010ba0c401, 0xa4a260109ca26010ba506010ad22501, 0x9ca280109ca27010ad226010ace2601, 0x9ca29010ad228010ace28010a4a2801, 0x40ad229010ace29010a4a2901, 0x9940000055400000334]
private def chunks3_0 : List Nat := [0x8004204018808034b5c161914100b5dc0443daac2040db72cf70b00b24d0093628ce24092538901f21d7892007e025f, 0x180baf4c6008d01082007093bac482008d011efb52080061982040282080095cb0502033c54080042427a11040069a91, 0x1083581001d43001d020020410021875c30800c81186450c00861d70da6c52001893070064acb53]
private def tree3 : CTree := CTree.leaf 6 6 63 63 29 9 tags3 (chunks3_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check3 : checkSymTree 944196 1045664 autsM3 autsA3 autsB3 specs3 (cubeToCls []) tree3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close3 : Refutes (944196, 1045664, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs3 tree3 autsMOK3 autsAOK3 autsBOK3 check3

private def keys : List Key := [(944204, 2065840, []), (944204, 2082224, []), (944196, 2065840, []), (944196, 1045664, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem closes : Batch keys := batch_cons close0 (batch_cons close1 (batch_cons close2 (batch_cons close3 (empty_batch))))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1.H4 := OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4.closes
