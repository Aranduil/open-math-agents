import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4
open private Key Refutes Batch batch_cons empty_batch checkSymTree cubeToCls
  CTree CTree.leaf isAutWord m8Word refuteSubtree_sound from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1
open Finset SimpleGraph

private def autsM0 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK0 : autsM0.all (isAutWord 8 m8Word) = true := by decide
private def autsA0 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 4, 3, 6, 5]]
private theorem autsAOK0 : autsA0.all (isAutWord 7 1714691) = true := by decide
private def autsB0 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 3, 2, 4, 5, 6], [0, 2, 1, 4, 3, 5, 6], [0, 2, 4, 1, 3, 5, 6], [0, 3, 1, 4, 2, 5, 6], [0, 3, 4, 1, 2, 5, 6], [0, 4, 2, 3, 1, 5, 6], [0, 4, 3, 2, 1, 5, 6], [1, 0, 2, 3, 5, 4, 6], [1, 0, 3, 2, 5, 4, 6], [1, 2, 0, 5, 3, 4, 6], [1, 2, 5, 0, 3, 4, 6], [1, 3, 0, 5, 2, 4, 6], [1, 3, 5, 0, 2, 4, 6], [1, 5, 2, 3, 0, 4, 6], [1, 5, 3, 2, 0, 4, 6], [2, 0, 1, 4, 5, 3, 6], [2, 0, 4, 1, 5, 3, 6], [2, 1, 0, 5, 4, 3, 6], [2, 1, 5, 0, 4, 3, 6], [2, 4, 0, 5, 1, 3, 6], [2, 4, 5, 0, 1, 3, 6], [2, 5, 1, 4, 0, 3, 6], [2, 5, 4, 1, 0, 3, 6], [3, 0, 1, 4, 5, 2, 6], [3, 0, 4, 1, 5, 2, 6], [3, 1, 0, 5, 4, 2, 6], [3, 1, 5, 0, 4, 2, 6], [3, 4, 0, 5, 1, 2, 6], [3, 4, 5, 0, 1, 2, 6], [3, 5, 1, 4, 0, 2, 6], [3, 5, 4, 1, 0, 2, 6], [4, 0, 2, 3, 5, 1, 6], [4, 0, 3, 2, 5, 1, 6], [4, 2, 0, 5, 3, 1, 6], [4, 2, 5, 0, 3, 1, 6], [4, 3, 0, 5, 2, 1, 6], [4, 3, 5, 0, 2, 1, 6], [4, 5, 2, 3, 0, 1, 6], [4, 5, 3, 2, 0, 1, 6], [5, 1, 2, 3, 4, 0, 6], [5, 1, 3, 2, 4, 0, 6], [5, 2, 1, 4, 3, 0, 6], [5, 2, 4, 1, 3, 0, 6], [5, 3, 1, 4, 2, 0, 6], [5, 3, 4, 1, 2, 0, 6], [5, 4, 2, 3, 1, 0, 6], [5, 4, 3, 2, 1, 0, 6]]
private theorem autsBOK0 : autsB0.all (isAutWord 7 2065568) = true := by decide
private def specs0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15), (2,16), (2,17), (2,18), (2,19), (2,20), (2,21), (2,22), (2,23), (2,24)]
private def tags0 : List Nat := [0x5e9370005eb270005ed170005e9350, 0x6aa02005e9378005eb278005ed178, 0x5cba2000543a20004c3a20004c382, 0x65ca20006542200064c220005d3a2, 0x5cbaa000543aa0004c3aa00065d22, 0x65caa0006542a00064c2a0005d3aa, 0x20f4000012140000110400065d2a]
private def chunks0_0 : List Nat := [0x3884011a5628818a144010501010610807a2037c48c0a10804589f1188045b46b0284e80d406286a, 0x2082608062b880316480184a300833a986008840]
private def tree0 : CTree := CTree.leaf 5 5 31 63 18 6 tags0 (chunks0_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check0 : checkSymTree 1714691 2065568 autsM0 autsA0 autsB0 specs0 (cubeToCls []) tree0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close0 : Refutes (1714691, 2065568, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs0 tree0 autsMOK0 autsAOK0 autsBOK0 check0

private def autsM1 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK1 : autsM1.all (isAutWord 8 m8Word) = true := by decide
private def autsA1 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 4, 3, 6, 5]]
private theorem autsAOK1 : autsA1.all (isAutWord 7 1714691) = true := by decide
private def autsB1 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 5, 4, 6], [0, 1, 3, 2, 4, 5, 6], [0, 1, 3, 2, 5, 4, 6]]
private theorem autsBOK1 : autsB1.all (isAutWord 7 1686432) = true := by decide
private def specs1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private def tags1 : List Nat := [0x568c50005e2c50005a8b50005e2b50, 0x5e2f58005a9350005ed250005a8c50, 0x569358005ed258005eb258005a6f58, 0x5ed260005eb260005e3060005a9358, 0x5e4e68005e2e68005a936000569360, 0x5a6f6800566f68005e2f68005eae68, 0x5a936800569368005ed268005eb268, 0x569370005ed270005eb270005e3070, 0x569378005ed278005eb278005a9370, 0x569380005ed280005eb280005a9378, 0x6aa020005aa020006b182005a9380, 0x4c3820006d2820006ca8200065a02, 0x4990a0004190a00065b8200054382, 0x6a10a0006210a0004210a0006990a, 0x65a0a0006b18a0005410a0004c10a, 0x62a1200065b8a0005438a0004c38a, 0x4c3920006d2920006ca9200065a12, 0x5439a0004c39a00065b9200054392, 0x543a20004c3a200065aa200065b9a, 0x65baa000543aa0004c3aa00065ba2, 0xff400065bb2000543b20004c3b2, 0x1104000010240000101400000ffc, 0x1214]
private def chunks1_0 : List Nat := [0x7af868d00d5392203e3270112291251890076d530e4e014264c01327a698051a4a69a850028d252a401b326a4c7011e41c3724d808f20e1c, 0x54b14280098f1d97310280004301001ac320c00330621c30010a06d0442002310354009d3d225a03400c1a2c60018fc50d00f5f0d18fc600, 0x5c3964d2701bc14a12184003008823092895ed02185724b84009524a4802c870e016d8500138c1c200cd54b131d1c02a2876d530e1c00401, 0x501d7245e10b8504f05336c501001609d020010b8c10054075c9178580de0891645c85003c8412e0060802a03ae48bc2430a1000c1005407, 0x58181002c351d04418006060c0070648180203c1c60e007139a7a5cc401400e18200ac0454249347010018200aca956b57261000c100560e, 0x1c201020020c0e001a708023830600104067c986060014b98843000ae160306002a70c140068e1800c101400e046cc9a92080021c15c03, 0x4043010004203020131d06000835404004047c1000215604]
private def tree1 : CTree := CTree.leaf 7 7 127 63 59 19 tags1 (chunks1_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check1 : checkSymTree 1714691 1686432 autsM1 autsA1 autsB1 specs1 (cubeToCls []) tree1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close1 : Refutes (1714691, 1686432, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs1 tree1 autsMOK1 autsAOK1 autsBOK1 check1

private def autsM2 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK2 : autsM2.all (isAutWord 8 m8Word) = true := by decide
private def autsA2 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 4, 3, 6, 5]]
private theorem autsAOK2 : autsA2.all (isAutWord 7 1714691) = true := by decide
private def autsB2 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 5, 6], [0, 2, 1, 4, 3, 5, 6], [0, 3, 4, 1, 2, 5, 6], [0, 3, 4, 2, 1, 5, 6], [0, 4, 3, 1, 2, 5, 6], [0, 4, 3, 2, 1, 5, 6]]
private theorem autsBOK2 : autsB2.all (isAutWord 7 1112496) = true := by decide
private def specs2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private def tags2 : List Nat := [0x5a6c50005ecb50005aab5000564b50, 0x5a9250005ecc50005aac50005a8c50, 0x5ab258005a9258005ab350005a9350, 0x56506000525060005ab358005a9358, 0x5ab260005a9260005ed06000527060, 0x5ece68005a4e68005ab360005a9360, 0x5a9368005ab268005a9268005ecf68, 0x5ab270005a9270005ed070005ab368, 0x5a9278005ed078005ab370005a9370, 0x5a9280005ab378005a9378005ab278, 0x43182005ab380005a9380005ab280, 0x4c182000631820005b18200053182, 0x6cc020004c30200062a020005d182, 0x6cc0a0006318a0004318a0006dd02, 0x62a120005d1920004c1920006dd0a, 0x6dd1a0006cc1a0006dd120006cc12, 0x6dd2a0006cc2a0006dd220006cc22, 0x1434000011040006dd320006cc32, 0x166c000016640000165c00001654]
private def chunks2_0 : List Nat := [0x8f2da8318e068e723004c18300481020028468c02352912c446011c34e9a22900a22a956a00458ca948050a632800fcd9a80fc03f387603f, 0x162c018167d0421800c41422c580308a10b008c10306001bf0600c83489620300661a74d101805edc40c0429a03722c6b804017b70408008, 0x34c9e0e1a1443462b43867c3cabd16002c7761828064f070e00206b31c3800e0b1dd861c018ad1035a060eec8937a3800a12c4680366a017, 0xcc170a020193c10c050908d5d07204df06000de320ac56860a00686763cabd0c0040d0ed068064f028500b00c9940402c6d26601020018b, 0x78205830910400790c10a010040800f1f84100015008001040403f020400318c843c026ceb01424235741ca137c040037e31908160429c, 0x101017c040020650100040c98400080bd04001812a59f02000c082240400406f01800404204]
private def tree2 : CTree := CTree.leaf 7 7 127 63 52 18 tags2 (chunks2_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check2 : checkSymTree 1714691 1112496 autsM2 autsA2 autsB2 specs2 (cubeToCls []) tree2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close2 : Refutes (1714691, 1112496, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs2 tree2 autsMOK2 autsAOK2 autsBOK2 check2

private def autsM3 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK3 : autsM3.all (isAutWord 8 m8Word) = true := by decide
private def autsA3 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 3, 2, 5, 4, 6]]
private theorem autsAOK3 : autsA3.all (isAutWord 7 483585) = true := by decide
private def autsB3 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 5, 6], [0, 2, 1, 4, 3, 5, 6]]
private theorem autsBOK3 : autsB3.all (isAutWord 7 2090416) = true := by decide
private def specs3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private def tags3 : List Nat := [0x5e9350005eb250005e9250005ed150, 0x5e3058005ed550005ed450005eb350, 0x5e5060005e3060005aae60005a8e60, 0x5e9260005ab060005a9060005e7060, 0x5ed460005eb360005e9360005eb260, 0x5aaf68005a8f68005e6f68005e4f68, 0x5a9068005e7068005e5068005e3068, 0x5aaf70005a8f70005e2f70005ab068, 0x5e9370005eb270005e9270005ed170, 0x5eb278005e9278005ed178005eb370, 0x5ed578005ed478005eb378005e9378, 0x5e9380005eb280005e9280005ed180, 0x51902005ed580005ed480005eb380, 0x52902000699020006190200059902, 0x5d1020006a902000629020005a902, 0x6a182000621820005a18200052182, 0x632020005b202000532020005d182, 0x5b282000532820005d2020006b202, 0x5d3020005d2820006b28200063282, 0x6a90a0003990a00064c020005d382, 0x64c120005d3920004c39200043992, 0x4c3a20005d32200064b220004c39a, 0x5d3aa00064b2a0006432a0005d3a2, 0xff400064c320005d3b200064c2a, 0x1104]
private def chunks3_0 : List Nat := [0xa71f86008053a0a000820611ac10a3db17391c20092e8785000c1010875b0f78384c2080223f3a10001061670300041049c080010c1e681, 0x70180053ed5cc60e140613ef631714d82800814200020c2c493221a00a001c305324010c1dd0e68f0e057e1402030fc380070c14c9005ac1, 0xb8242803c1c4800f612a4b21c0224764380529ee86000d42aba1402656b2e0300042029208001040c2440a080059681f460c140187ed8f89, 0x37d7060e86b25495c3809204330bc29bbb326ea95356808012345d3a444500245085412002af637c3005ac99de0a0028109242009514286, 0x414a0200084080008502001010729d860f7d80abc0400276265065c32f0ba54c9870008206037edaebc1e01935827d1aa20616a004004, 0x804181]
private def tree3 : CTree := CTree.leaf 7 7 127 63 40 20 tags3 (chunks3_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check3 : checkSymTree 483585 2090416 autsM3 autsA3 autsB3 specs3 (cubeToCls []) tree3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close3 : Refutes (483585, 2090416, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs3 tree3 autsMOK3 autsAOK3 autsBOK3 check3

private def autsM4 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK4 : autsM4.all (isAutWord 8 m8Word) = true := by decide
private def autsA4 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 3, 2, 5, 4, 6]]
private theorem autsAOK4 : autsA4.all (isAutWord 7 483585) = true := by decide
private def autsB4 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 5, 4, 6], [0, 1, 3, 2, 4, 5, 6], [0, 1, 3, 2, 5, 4, 6]]
private theorem autsBOK4 : autsB4.all (isAutWord 7 1686432) = true := by decide
private def specs4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private def tags4 : List Nat := [0x5e2910005e2810005e4710005e2710, 0x569310005ed210005eb210005e4910, 0x5e2918005e4618005e2618005a9310, 0x569318005ed218005eb218005e4918, 0x5e2920005e2720005e2520005a9318, 0x5ed228005eb228005e2828005e2628, 0x5e4730005e2730005a932800569328, 0x5a933000569330005ed230005eb230, 0x5a933800569338005ed238005eb238, 0x5a934800569348005ed248005eb248, 0xb54a2010b9882010b90620108906201, 0x91ca3010b5622010a4a220109ca2201, 0xba4e5010b5623010a4a230109ca2301, 0x9ca26010b5625010a4a250109ca2501, 0x9ca27010ba507010b5626010a4a2601, 0xa4a290109ca29010b5627010a4a2701, 0x240000000c000000040b562901, 0x64000000540000003c00000034, 0x564000005540000033400000114, 0xbb400000994000007740000056c, 0xdd4]
private def chunks4_0 : List Nat := [0x183af3c00e9b3e7401d3c6dd1d006d5860e0579c00851027cace1b3e08038727d03a3e014a478009a34289f2400f1ea348f918085294a9, 0x32e883082453406014941401492120274956a850400068d00611d8300f0081008044e9e04dab02016ae102578800091a04000e1d9cacf20, 0x22130206491468851137c4c0254c52094010a1c48a441347654b2ba0183af32012a60b0550c2201ab63269b9000c591022cc4000620200, 0xc1ca2468080029678986110a64d22ada1d0e00b986e18013110a1c48b1a39222091c838d1d9604001342e61bc52aac307580801228d1212, 0xa003090a0013f809d441040020204014824880100041c5851aa810068ec316a0785ab3e5458056a858b00a4a12681838020183001108982, 0x2001031e0800206382000220100020818c0200283540c0040a043b41618a888a2450100a620a00a618900141ab0e001843c0c0020214534, 0x8080b3]
private def tree4 : CTree := CTree.leaf 7 7 127 63 54 17 tags4 (chunks4_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check4 : checkSymTree 483585 1686432 autsM4 autsA4 autsB4 specs4 (cubeToCls []) tree4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close4 : Refutes (483585, 1686432, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs4 tree4 autsMOK4 autsAOK4 autsBOK4 check4

private def autsM5 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK5 : autsM5.all (isAutWord 8 m8Word) = true := by decide
private def autsA5 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 3, 2, 5, 4, 6]]
private theorem autsAOK5 : autsA5.all (isAutWord 7 483585) = true := by decide
private def autsB5 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 5, 2, 3, 4, 1, 6], [0, 5, 2, 4, 3, 1, 6]]
private theorem autsBOK5 : autsB5.all (isAutWord 7 1280800) = true := by decide
private def specs5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private def tags5 : List Nat := [0x5e2910005a4810005e2810005e2710, 0x5e261800569310005ed210005a4910, 0x569318005ed218005e2918005e2818, 0x569328005ed228005e2920005e2520, 0x5693480056934000569330005ed230, 0xb946201089462010b90620108906201, 0xaca22010a4a220109ca22010b988201, 0x9ca23010b5622010b5222010b4e2201, 0xb5223010b4e23010aca23010a4a2301, 0xaca25010a4a250109ca25010b562301, 0xba506010b5625010b5225010b4e2501, 0xb4e26010aca26010a4a260109ca2601, 0x9ca28010ba507010b5626010b522601, 0xb5228010b4e28010aca28010a4a2801, 0xaca29010a4a290109ca29010b562801, 0x40b5629010b5229010b4e2901, 0x994000007740000033400000114, 0xdd400000bb4]
private def chunks5_0 : List Nat := [0x6ee1c9318005c38b1840914b0500822c5802e8ce870c3458c160112042306002a58c0d1a020422a5401a36703870074f1f0e740254690623, 0x10b028632381800e74605221403b74f0a1100fdebe283000b1030400184c8ad5e4860062c1912260173122300073a301930601a356c4c980, 0x2020c3010004e810004382000c081011a2c4020823302001850600c0d10147aa564028030342a91e200264ea0805002ca8a3a1c189]
private def tree5 : CTree := CTree.leaf 7 7 127 63 29 13 tags5 (chunks5_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check5 : checkSymTree 483585 1280800 autsM5 autsA5 autsB5 specs5 (cubeToCls []) tree5 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close5 : Refutes (483585, 1280800, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs5 tree5 autsMOK5 autsAOK5 autsBOK5 check5

private def autsM6 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK6 : autsM6.all (isAutWord 8 m8Word) = true := by decide
private def autsA6 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 3, 2, 5, 4, 6]]
private theorem autsAOK6 : autsA6.all (isAutWord 7 483585) = true := by decide
private def autsB6 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 3, 4, 1, 2, 5, 6]]
private theorem autsBOK6 : autsB6.all (isAutWord 7 1037744) = true := by decide
private def specs6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private def tags6 : List Nat := [0x5e9350005e9250005e8b50005e2b50, 0x5e9358005eb258005e9258005eb350, 0x5eb260005e9260005e2e60005eb358, 0x5e4f68005e2f68005eb360005e9360, 0x5e9368005eb268005e9268005e3068, 0x5eb270005e9270005e2f70005eb368, 0x5eb278005e9278005eb370005e9370, 0x5eb280005e9280005eb378005e9378, 0x6990200041902005eb380005e9380, 0x4c1820006a1820005d1020004c102, 0x4c3820006b2820006b2020005d182, 0x6a18a0006a90a0006990a0005d382, 0x4c3920005d1920005d38a0004c38a, 0x4c3a20005d39a0004c39a0005d392, 0x4c3b20005d3aa0004c3aa0005d3a2, 0x111c00001114000011040005d3b2]
private def chunks6_0 : List Nat := [0x6834735100058c6a1c00a04180022e61c8200e0d1972080010cfc1320e25881001808600b0308621803280258ac000c0ac081568100f8183, 0x2a2401228d84003671d85000c40b18102a82855984004c9330a002054c10003464c9084a102a9100068e662002e60183800c1c3000e20380, 0x788513d060008204015aa040cb05040011606e8e830059d3b3c0c00302040010e11789020048a1ee8e9e76240086e4cab614008051e21bb6, 0x30218080040538100080a40600182080800422d84372a100122645b84000819f40f4180]
private def tree6 : CTree := CTree.leaf 6 7 127 63 38 10 tags6 (chunks6_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check6 : checkSymTree 483585 1037744 autsM6 autsA6 autsB6 specs6 (cubeToCls []) tree6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close6 : Refutes (483585, 1037744, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs6 tree6 autsMOK6 autsAOK6 autsBOK6 check6

private def autsM7 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK7 : autsM7.all (isAutWord 8 m8Word) = true := by decide
private def autsA7 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 4, 3, 6, 5]]
private theorem autsAOK7 : autsA7.all (isAutWord 7 1714691) = true := by decide
private def autsB7 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 5, 2, 3, 4, 1, 6], [0, 5, 2, 4, 3, 1, 6]]
private theorem autsBOK7 : autsB7.all (isAutWord 7 1280800) = true := by decide
private def specs7 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private def tags7 : List Nat := [0x569350005ed250005e2c50005e2b50, 0x569360005ed26000569358005ed258, 0x5ed268005e2f68005e4e68005e2e68, 0x569370005ed270005e307000569368, 0x5ed28000569378005ed278005e3078, 0x4c3820006aa020006b18200569380, 0x6a10a0006990a0005c38200054382, 0x64b8a0005c38a0005438a0004c38a, 0x543920004c39200065b8a0006538a, 0x65b920006539200064b920005c392, 0x64b9a0005c39a0005439a0004c39a, 0x543a20004c3a200065b9a0006539a, 0x65ba2000653a200064ba20005c3a2, 0x64baa0005c3aa000543aa0004c3aa, 0x543b20004c3b200065baa000653aa, 0x65bb2000653b200064bb20005c3b2, 0x1214]
private def chunks7_0 : List Nat := [0x181c02c5ab868600a552b1a140010a04007101911f0a140213c1440040742870008c071008023489440800993a8106001832682040104183, 0x241010070e5d130801ab66e4c180161430c0400184020400202240803670389001c5091a1c02f60c480d003c5080a2450064cda101000286, 0x182025c0800a08202003840d1e10005040c180220c212060010528182807cfe0150c01dbc2af42800404b020004102001cb820400103]
private def tree7 : CTree := CTree.leaf 7 7 127 63 34 6 tags7 (chunks7_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check7 : checkSymTree 1714691 1280800 autsM7 autsA7 autsB7 specs7 (cubeToCls []) tree7 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close7 : Refutes (1714691, 1280800, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs7 tree7 autsMOK7 autsAOK7 autsBOK7 check7

private def autsM8 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 2, 1, 4, 3, 6, 5, 7], [1, 0, 3, 2, 5, 4, 7, 6], [1, 3, 0, 5, 2, 7, 4, 6], [2, 0, 4, 1, 6, 3, 7, 5], [2, 4, 0, 6, 1, 7, 3, 5], [3, 1, 5, 0, 7, 2, 6, 4], [3, 5, 1, 7, 0, 6, 2, 4], [4, 2, 6, 0, 7, 1, 5, 3], [4, 6, 2, 7, 0, 5, 1, 3], [5, 3, 7, 1, 6, 0, 4, 2], [5, 7, 3, 6, 1, 4, 0, 2], [6, 4, 7, 2, 5, 0, 3, 1], [6, 7, 4, 5, 2, 3, 0, 1], [7, 5, 6, 3, 4, 1, 2, 0], [7, 6, 5, 4, 3, 2, 1, 0]]
private theorem autsMOK8 : autsM8.all (isAutWord 8 m8Word) = true := by decide
private def autsA8 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 4, 3, 6, 5]]
private theorem autsAOK8 : autsA8.all (isAutWord 7 1714691) = true := by decide
private def autsB8 : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 5, 6], [0, 2, 1, 4, 3, 5, 6]]
private theorem autsBOK8 : autsB8.all (isAutWord 7 2090416) = true := by decide
private def specs8 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private def tags8 : List Nat := [0x5eb250005e9250005e6b50005e2b50, 0x5eb258005e9258005ed550005eb350, 0x5e2f68005e2e68005eb358005e9358, 0x5eb368005e9368005eb268005e9268, 0x5e9270005e3070005ed568005ed468, 0x5e3078005eb370005e9370005eb270, 0x5eb378005e9378005eb278005e9278, 0x5e9380005eb280005e9280005ed180, 0x6b182005ed580005ed480005eb380, 0x4c3820005d3020006aa020005d182, 0x4c38a0006b18a00064c020005d382, 0x4c3a200064c1a0005d39a0005d38a, 0x5d3b20005d3aa0004c3aa0005d3a2, 0x12140000110400064c32]
private def chunks8_0 : List Nat := [0x4af08092b582da906c1c8b410092ad081de80801051aa5805154d6d5e7f44c0821d1601d8a3d15014c165f1500515c54, 0x1ca0e60802c3146a830031250c09762c00872ae2803092802596b3240c9b7332404c108722e2002d420034f46f1c0390, 0x1010810030600400c18440031350c005510005e7c20c00480b45a62580809f6080081040202]
private def tree8 : CTree := CTree.leaf 6 6 63 63 29 11 tags8 (chunks8_0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem check8 : checkSymTree 1714691 2090416 autsM8 autsA8 autsB8 specs8 (cubeToCls []) tree8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem close8 : Refutes (1714691, 2090416, []) := by
  intro G _ hm hmin hc
  exact refuteSubtree_sound hm hmin [] hc specs8 tree8 autsMOK8 autsAOK8 autsBOK8 check8

private def keys : List Key := [(1714691, 2065568, []), (1714691, 1686432, []), (1714691, 1112496, []), (483585, 2090416, []), (483585, 1686432, []), (483585, 1280800, []), (483585, 1037744, []), (1714691, 1280800, []), (1714691, 2090416, [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem closes : Batch keys := batch_cons close0 (batch_cons close1 (batch_cons close2 (batch_cons close3 (batch_cons close4 (batch_cons close5 (batch_cons close6 (batch_cons close7 (batch_cons close8 (empty_batch)))))))))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H4 := OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4.closes
