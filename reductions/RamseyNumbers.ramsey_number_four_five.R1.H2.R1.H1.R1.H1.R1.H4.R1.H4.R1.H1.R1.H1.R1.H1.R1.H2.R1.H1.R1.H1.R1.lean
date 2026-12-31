import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

open Finset SimpleGraph
open private Model Model.noK4 Model.noI5 Model.noTri Model.outR Model.adj01 Model.degL Model.degR mkModel feCanon feCanon_eq fsCanon fsCanon_eq ofNat_eq_vertex model_of_compact permOK_of_compact compact_permOK scoreFromPerm_foldl_eq filter_01_card model_not0M model_0AB model_common01 exists_lexmin_orbit Model_comap PermOK scoreFromPerm freeEdgesSym freeEdgeList vertex refuteCubeTree_sound CTree from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_0 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 666115 105120 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 666115 105120 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x80000000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x2000000000000000000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 4, 3, 6, 5], [1, 0, 5, 6, 4, 2, 3], [1, 5, 0, 4, 6, 3, 2], [2, 0, 6, 5, 3, 1, 4], [2, 6, 0, 3, 5, 4, 1], [3, 4, 5, 2, 0, 6, 1], [3, 5, 4, 0, 2, 1, 6], [4, 3, 6, 1, 0, 5, 2], [4, 6, 3, 0, 1, 2, 5], [5, 1, 3, 2, 6, 0, 4], [5, 3, 1, 6, 2, 4, 0], [6, 2, 4, 1, 5, 0, 3], [6, 4, 2, 5, 1, 3, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 3, 2, 5, 4, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)] [43] [85] (CTree.leaf 2 2 3 63 1 3 [0x2ae0000015d00000004] [0xe5]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_1 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 666115 105120 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 666115 105120 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x4000000000002000000000080000000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x0 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 4, 3, 6, 5], [1, 0, 5, 6, 4, 2, 3], [1, 5, 0, 4, 6, 3, 2], [2, 0, 6, 5, 3, 1, 4], [2, 6, 0, 3, 5, 4, 1], [3, 4, 5, 2, 0, 6, 1], [3, 5, 4, 0, 2, 1, 6], [4, 3, 6, 1, 0, 5, 2], [4, 6, 3, 0, 1, 2, 5], [5, 1, 3, 2, 6, 0, 4], [5, 3, 1, 6, 2, 4, 0], [6, 2, 4, 1, 5, 0, 3], [6, 4, 2, 5, 1, 3, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 3, 2, 5, 4, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)] [43, 85, 134] [] (CTree.leaf 5 5 31 63 15 7 [0x5e3060005e2f58005e2c50005e2b50, 0x6b282005e3070005e2f68005e2e68, 0x8840006aa120006b18a0006a10a, 0x110400000ee400000cc400000aa4, 0x43500001324] [0x48a080726042019103031d020cca181af890e92020c4ac6904a31049ef049ad04a10049ce0498c, 0x89ee284024880393442]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_2 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 666115 105120 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 666115 105120 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x2000000000080000000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x10004000000000000000000000000000000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 4, 3, 6, 5], [1, 0, 5, 6, 4, 2, 3], [1, 5, 0, 4, 6, 3, 2], [2, 0, 6, 5, 3, 1, 4], [2, 6, 0, 3, 5, 4, 1], [3, 4, 5, 2, 0, 6, 1], [3, 5, 4, 0, 2, 1, 6], [4, 3, 6, 1, 0, 5, 2], [4, 6, 3, 0, 1, 2, 5], [5, 1, 3, 2, 6, 0, 4], [5, 3, 1, 6, 2, 4, 0], [6, 2, 4, 1, 5, 0, 3], [6, 4, 2, 5, 1, 3, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 3, 2, 5, 4, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)] [43, 85] [134, 148] (CTree.leaf 6 6 63 63 28 14 [0x4706300027063000170630000f063, 0x564c5000568b5000526b5000564b50, 0x4c382005a6c5000526c50005a4c50, 0x4390a00065b82000653820005cb82, 0x5438a0005b90a0005390a0004b90a, 0x77400065b92000653920005cb8a, 0x7c4000007ac0000079c00000784, 0x154400000804000007f4000007dc, 0x156c000015640000155c0000154c, 0x4a60000043600001574] [0x9820806279810406279841006279830c09d841418e0189c91a046528600680602634c2092406279974c938f1c9027618, 0x34c2054c10019d899f19289154234c1430202820031017810031017410010977010010976d70189d76970189d95c0627, 0x30422410019d84010016140c00810408020809a70d88444559021d63cb0800e28c400e0c30030608430019989df]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_3 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 666115 105120 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 666115 105120 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x2000010000000000000002000000000080000000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x4000000008000000000000000000000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 4, 3, 6, 5], [1, 0, 5, 6, 4, 2, 3], [1, 5, 0, 4, 6, 3, 2], [2, 0, 6, 5, 3, 1, 4], [2, 6, 0, 3, 5, 4, 1], [3, 4, 5, 2, 0, 6, 1], [3, 5, 4, 0, 2, 1, 6], [4, 3, 6, 1, 0, 5, 2], [4, 6, 3, 0, 1, 2, 5], [5, 1, 3, 2, 6, 0, 4], [5, 3, 1, 6, 2, 4, 0], [6, 2, 4, 1, 5, 0, 3], [6, 4, 2, 5, 1, 3, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 3, 2, 5, 4, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)] [43, 85, 148, 169] [134, 99] (CTree.leaf 6 6 63 63 23 12 [0x5a652000526520005a452000564520, 0x526720005a47200056472000568520, 0x9ca2401089ca20100568720005a6720, 0xb5624010b5224010ace24010a4a2401, 0xac4e5010a44e50109c4e5010944e501, 0xace25010a4a250109ca25010b44e501, 0xa4a270109ca27010b5625010b522501, 0xc0b5627010b5227010ace2701, 0x144000001340000011c0000001c, 0x31e000002ad0000015d] [0x402e75cf30e1877c600b9e030e7140455d700b9cc38629c7002e090b00b9618cb00b9628408272cb027821800966820, 0x1450200421436050010a09dd5081531802cf3460820200671d510258200b0609cd3db4490951802e780e3173c644109a, 0x20606410061411010060420c20069e04860021419c825e18014b405006145027802293]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_4 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 666115 105120 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 666115 105120 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x2000010000000000008002000000000080020000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x4000000000000000000000000000000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 4, 3, 6, 5], [1, 0, 5, 6, 4, 2, 3], [1, 5, 0, 4, 6, 3, 2], [2, 0, 6, 5, 3, 1, 4], [2, 6, 0, 3, 5, 4, 1], [3, 4, 5, 2, 0, 6, 1], [3, 5, 4, 0, 2, 1, 6], [4, 3, 6, 1, 0, 5, 2], [4, 6, 3, 0, 1, 2, 5], [5, 1, 3, 2, 6, 0, 4], [5, 3, 1, 6, 2, 4, 0], [6, 2, 4, 1, 5, 0, 3], [6, 4, 2, 5, 1, 3, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 3, 2, 5, 4, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)] [43, 85, 148, 169, 99, 29] [134] (CTree.leaf 9 9 511 63 230 46 [0x1803908b1803508b1802b08b1800f08b, 0x1003518b1002b18b1000f18b1c00f08b, 0x564810005e28101402b18b1003918b, 0x5a681000526810005e4810005a4810, 0x5a491000564910005e291000568810, 0x5e261800568910005a691000526910, 0x5a661800526618005a461800564618, 0x5a471800564718005e271800568618, 0x56452000568718005a671800526718, 0x5a652000526520005e4520005a4520, 0x5e4720005a47200056472000568520, 0x5e292000568720005a672000526720, 0x526920005e4920005a492000564920, 0x564628005e262800568920005a6920, 0x568628005a6628005e4628005a4628, 0x5e4828005a482800564828005e2828, 0x5e283800568828005a682800526828, 0x526838005e4838005a483800564838, 0xa1062010910620100568838005a6838, 0xb9462010a146201091462010b906201, 0xbd862010bd462010bd062010bcc6201, 0xb1882010a1882010998820109188201, 0xa9ca2010a1ca201091ca2010b988201, 0x91cc2010a48a2010b9ca2010b1ca201, 0xbccc2010b9cc2010b1cc2010a1cc201, 0x9c8e2010bd8c2010bd4c2010bd0c201, 0xbd8e2010bd4e2010bd0e2010bcce201, 0x92083010bdaa2010bda82010bd66201, 0xb2083010aa083010a20830109a08301, 0x924a3010bd883010bd483010bcc8301, 0xb24a3010aa4a3010a24a30109a4a301, 0xa25030109a503010a48a3010ba4a301, 0xbcd03010ba503010b2503010aa50301, 0xbcd23010bd903010bd503010bd10301, 0xbd663010bd923010bd523010bd12301, 0x9a0c4010920c4010bdaa3010bda8301, 0xbccc4010b20c4010aa0c4010a20c401, 0x9c50401094504010bd8c4010bd4c401, 0x9ca24010b4504010ac504010a450401, 0xb5624010b5224010ace24010a4a2401, 0x924e5010bdaa4010bda84010bd66401, 0xb24e5010aa4e5010a24e50109a4e501, 0xacce5010a48e50109c8e5010ba4e501, 0xa4a250109ca25010b5125010acd2501, 0x924e6010b5625010b5225010ace2501, 0xb24e6010aa4e6010a24e60109a4e601, 0x92506010a48e60109c8e6010ba4e601, 0xb2506010aa506010a25060109a50601, 0xbd506010bd106010bcd06010ba50601, 0xbd126010b5126010bcd26010bd90601, 0xbda86010bd666010bd926010bd52601, 0xbcd27010acd270109c927010bdaa601, 0xbd927010bd527010bd127010b512701, 0x9ca28010bdaa7010bda87010bd66701, 0xb5628010b5228010ace28010a4a2801, 0xbd669010bdaa8010bda88010bd66801, 0x240000000c0bdaa9010bda8901, 0x6c00000064000000540000003c, 0xbc0000009c0000008c0000007c, 0x11c000000dc000000cc000000c4, 0x16c000001540000014400000134, 0x1c4000001ac000001940000017c, 0x204000001f4000001dc000001d4, 0x27c00000264000002440000022c, 0x55c000005540000029c0000028c, 0x5a4000005940000057c0000056c, 0x5cc000005c4000005bc000005b4, 0xed0000031d000002ad0000015d] [0x7f3c4011086bf5e200872a5723778002210d2cbc4b20088435e0590043a1a4d2c8609a00874361e180f18e240087c34bc500f44401108182c2483608021d0d41b043083004420703, 0x1b29da4002cbc160af26bc9acd2353f84e9e4e0a46ca759b81c42a0aa90b4561905076582b0013e9d130acb4fc7cbedf4fe000e8802647bf4010f87441e30280bfe00f10040e1af1, 0x7bbe0acd73608d182134b402c69004361f0e8196620a941bc1e4f105ae49afd79bd1eaf67bbe0acb057861a49f4ebf9aed4191e1481f1522918534f05c6a4c68085a40013a78522f, 0x41bc172a9793cde2187a02dea4d7b3f5eeaf583e0acd270a24d2fe13a79382f69b5462213c291105105058a80a0043e06598843a1ab90c34912e154a0de0f27882c9afd79bd1eaf6, 0x4930010e86c3e07100c079e063091b00059791a4d2002b43e0a30419107aa9348022103090c09a300044207042b0022103091344c2c19a902c0087a0c144405800b31081c3a1f0d, 0x52ae4383b3e3400110818489ac0339181ace2d18066e925ba1720086c39c6a9004361f0e418283c473e8dc80a42d0381853369bccc0d0a301c28b262218c1c2b8021d0d0a8d09857, 0x67168c0267492dd0d3000301a6f6700221030918ca07f5ab41a41c33b398a4023a90b4143f802210309140a8ce439008ea42d051a4008840c244d230359c5a300cdd24b7433800b5, 0x78b69b0982b849c8e5731406e7f69a6de035411fc010e2b442070578b69b0982b848a03731a6c6ac06a1008ee37800221031a8489aa4550cc509d1a09d5ce300211841c6a0009a46, 0x790c9e650490c0035130f93aac1a09c50ae3f801530d87c3a2103091b0a03731b91cae6413486a1e0015a0710874361f0578b69b0982b848fe180f18c300054c361e568840e1d05, 0x72395cc6c09141a6db529046e4d5cb4118510793cca1d33030be262a92c34410044206a98795a1d0d82bc5c8e5731b0245069a6c3cdb1b98c9a181ab00fee316080960c299b4cc5c, 0x81aa61d0d8795a0af172395cc6c09141a69b1b98c9b0683c203c432093cbe5a3f8b03c0025968407f0042418143797c0040130f98a5c06154961a27802210354c3a1b0f2b0620af1, 0x339b81e5132071720006840d0ae0043a1a5a522a84e0d2a19cdc6f09b3d6e811a1e812be07944c81c56001530d87c3a21032b415e26c091406e630b271c8e57334c3cdb2510c0110, 0x2ba7938310a0021d0d2a19cdc6f09b8114c92185512c80482400672a144c81c21800ad038843a1b05789b03012280dcc6164e27486dc4d0bc8cac2021988ae2a19d7285618243000, 0x2d1a04c4319289462f188914e4c00385c48b650c52aa13b13110c60e10c010985060010e36134a0261b98c585a524282a002b43a0af136061060a3e9008e372d2901c0906851b8e2, 0x7a3d5ecf77c3f85e9e121311e26280015eb013930010e31978743757ac04e240015a0710874160cf183c20d8144bc302a12051f46e1885930582b5128cee2f188814e4e12050007d, 0x4214420390043a1a4c3e2c872cc66b143238462c4f628212818436031e86c002609d62a5148e140cd1a868727c3e0021c3a1babd602744000b30f81c3828c18882c604d6a98c6ef3, 0x2a61b0e8785183128882c605022058e08f4e27510363d390401a72b35cc1974231d2ea553addeec3d94000ee769ec010e86c41828d471510e196232ccc390319586043d0010e54, 0x60c4a220b18135aa631bbcde8f57b3ddf0fe17a78484c20098aa7c2e3e4461f2c235741c11800983f6703566b22c0a44e92528f068356396000df6f0f8184a2e17001124314c187c, 0x73448b4ec5509d427e3e0bc485443834fc00743add4a10043e20c18882c2c448921dbcc53f89038d43e1905e012922c001d0db2c5e0089330cac30e3501e6412000b30f81c38a014, 0x672e5ba020037c9e4a278021ec18882c2c44891510e0d23180967a50801530f87434163060c442c9d4e112244c72395cc8b2334cb47e433101aba2a19c107e002a61d0d87931c8e5, 0x2c2e8a81c27801530d8743c280b1830622164ea708850891f942023e154963610391d2e5743989e0087851831105858885089134482f292149e460118096190d3340400883062402, 0x10021f0e0a304a023221f09eed058c222164ea72245c06950041c1b960b0008702c60c1888593a9c262a86e4645980010f8714028c189444163022059389d278dd104c2a9708c0d, 0x118021e0b1827538c126910c65e7e8f55eb0138f4003013058b4d5158a94023002a61b0e8794028c1894441630119102c4f4e275da7b77980b05525a206c7a7200838e543315ccd3, 0x591b84e2907a9524341e2f8a2007e098bc0087c41831228a30c6a1222109edf6f0300266291943a58004499c0d622e50ac30e93c00c18944416302688caa4b4e2747a883d06434cd, 0x18000d2140108d30230012092db11800d202168b93e140043a070f2c851824d058c223122800918232c0dde6f47abd9eef87cbe9f65e7f270a20200448a31126100b83f423381ab3, 0x3ac2c62e219258ee1c11800ac6981c41830683c2024830706218140008c04c101000d22305851380226c462426180cd487810234e821249c4040034936229c1327856a4198c464e2, 0x1a225901d2880221033485182f136048145a270b056203b9400110819a582f136048149c0a08cb44e160ac407724000ad1081c38d29c0a27982f1091b0fa378341e10832009a1894, 0x4b91c8c87280007a7a24002071034b0424f141828d87d21a5c1c472016886002b442070e3492182f1091b0fa378341e10830a14080268642ca22e158c8d0432180144a318b8114c9, 0x4d9259cda0f00086638920cbc7c303509edf0f22cb01e0015a21033490e0d078426cbe2e20879c6450f002245443834c00033b141a5e00438d24388a75384c1b98e245525968fe48, 0x3823c7a883d06840cd74865d08c110d9c8e6728b8010e34a75384389444044c1b8792e7047920401a55b344e1955230441e0043a1e692810e229d4e1306e630107888475589d542e, 0x31a843855258699a1910231d22212070006954c3e1b0e4ea70aa4b740d9c8e672890002e2198d43110f102247c2f161a81c120bcc8524283c380034aa61f0d870793a9c21c4a2297, 0xf0b8809d4e0083837443ccaaf4303d5ecf77c3e440bb5a08966b11f89c50df6f16d4c93060d0486d5e804380059ac4762400444803e6f8347e6f5904c78bf1100087110f0b88112, 0xf000d2a986c3a1e43894443c2e20071e2e472b98445525ba1d2202321c380034c3887110e3c46e1e1710224023e180bcd427b7db60c369981e523087444002c9a61f03874408711, 0x5b01804008840c381e8610c9b1113169481819c20162217000d25683c184400871a4864d888704d120f0cd060a0591de25a1b8241adc4d95c601e0010c9b110e0994878158808c74, 0x300004a817000d29e15800d2a0100021c370f00004d70e00004d60b800d30e86808864d88c4838260f0b8582b0518cd49f500cc6e2a3c2f098af581ac4029469d166a72105ce290, 0x1188540087b98420087435ca200043d52e40e000d29d0b800d29c0580183128893416261985948780b870c62a0f878402b461cd5e4c2292850bc392445c06108d56a06004361c06, 0x30178f8d427b79be0c3699802523287406008800402000e08042c1888780c3d8939cf41a153319ac50ca30a6860206d84640180c01100180c00061eb062452428100800880100800, 0x89234a4850894cda6607865a88f2a9785600018105630198d46c0625be408008740df0360043dee350043dec330043a06f518000d2f415800d2597981000061eb0625110f00c9670, 0x3001c00040302c2e03260f58312182311c1b6132c663859ac40e426281c00061eb051e553e0cc00060585c064c1eb06242f0e8e596cd120f8e08f038c0010d8701c0e00020187ac1, 0x5324c0234122f402000302c2e032630622041d1551e3f0681c5600011740e00020187ac18901dbadf43310328f2a9809e04000100c3d60c485607661958611299b4cc0f0cb511e55, 0x7948ca1d12000d297110022103090480003360180004030100103884200c000088808000080c060034bc4060060c440c0b0b8f4064c020e91e5515971bcdf1f03166b13689c505b, 0xc0c83094443c630b090aa4b138a998cd0ca30a62b0db08c810080000c83091490a111580006064184a221e43b1434270000c02064184a221e3185844603e030bcce36999a8de, 0x3caf41011004361c080400221030281400026889c00694d89000694c06c000300c443c630836db2ce2011cb41a0000c0c83094443c630b090aa4b080691a8e1c8645e6632b0c2210, 0x469481ed80d9008e572d2902c5f6705c5c02120a1542d13814f2bd0400800025c00800030200435110f18c20cc32844da6607b6036402395cb4a40b17d9c17170910428550b44e05, 0x18841c00070801c00018701c0003048fa0a071008e5a02800061088878c6020282080472d00800010200c44158602000040086018228601400060181002110d4443c63081b4cc1d, 0x618cb44701000020403008201202828fa8a11052190b189d84c2c2d03c0003008100c1001048147d0f01444148642c1c26119444a3217008000e27169ce2c0f8656e9518838000e, 0x5b2003a02001a532150000c0c0288878c61141a1988162a92c32110000e221e3182080472d044000200840200034a68200001005b40f0000802dc060000c03080081f110414c3c40, 0x8082808000040b0c028000a01110040008010140a0003a0c1000010480e00018100c01010301e10888203c6308c241a072a1bc12b91f90826160aa057e0b2791d542d558a55a34, 0x14020419014000503b880a000402c022604000100211808000904004060a0203810000382814000580c3c030001c0c7d058000a0603a281200020042031028000a040442c0800, 0x408020040a030301ca201]) (by decide) (by decide +kernel)

def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let c : Nat → Fin 24 := Fin.ofNat 24
  let a := fun x y => G.Adj (c x) (c y)
  let L := univ.filter fun v : Fin 24 => v.1 < 10
  let R := univ.filter fun v : Fin 24 => 10 ≤ v.1
  let fc := fun (v : Fin 24) S => (S.filter (G.Adj v)).card
  let eb := fun w x y : Nat => (x != y) && w.testBit (max x y * (max x y - 1) / 2 + min x y)
  let r := List.range; let g := fun k n => (r n).map (k + ·)
  let bk := [(2,8,11836064),(10,7,666115),(17,7,105120)]
  let fe := (g 2 8).map (1, ·) ++ (g 1 9).flatMap (fun u => (g 10 14).map (u, ·)) ++ (g 10 7).flatMap (fun u => (g 17 7).map (u, ·))
  let m := g 2 8 ++ [1]
  let sc : Equiv.Perm (Fin 24) → Nat := fun s => ((g 17 7 ++ g 10 7 ++ m).flatMap fun u => (g 10 7 ++ g 17 7 ++ m).flatMap fun v => let x := min u v; let y := max u v; if x < y && (x < 2 || (x < 10 && 10 ≤ y) || (x < 17 && 17 ≤ y)) then [(x, y)] else []).eraseDups.foldl (fun q p => 2 * q + if G.Adj (s (c p.1)) (s (c p.2)) then 1 else 0) 0
  (∀ S ⊆ L, ¬G.IsNClique 3 S) → (∀ S ⊆ R, ¬Gᶜ.IsNClique 4 S) → a 0 1 →
  (∀ i < 8, ¬a 0 (2 + i)) → (∀ i < 7, a 0 (10 + i) ∧ ¬a 0 (17 + i)) →
  (∀ v ∈ L, fc v L ≤ 4 ∧ fc v R ≤ 8 ∧ 7 ≤ G.degree v) →
  (∀ u ∈ R, 5 ≤ fc u R ∧ 2 ≤ fc u L ∧ fc u L ≤ 8 ∧ 8 ≤ G.degree u) →
  fc 1 (R.filter (G.Adj 0)) ≤ 3 →
  (∀ p ∈ bk, ∀ i j : Fin p.2.1, i < j → (a (p.1 + i.1) (p.1 + j.1) ↔ eb p.2.2 i.1 j.1 = true)) →
  (∀ s : Equiv.Perm (Fin 24), s 0 = 0 → s 1 = 1 → let t := fun x => (s (c x)).1
    (∀ p ∈ bk, (∀ i : Fin p.2.1, p.1 ≤ t (p.1 + i.1) ∧ t (p.1 + i.1) < p.1 + p.2.1) ∧
      ∀ i j : Fin p.2.1, eb p.2.2 i.1 j.1 = eb p.2.2 (t (p.1 + i.1) - p.1) (t (p.1 + j.1) - p.1)) →
    sc 1 ≤ sc s) →
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x2000810000000000008002000000000080000000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x4000000000000000000000000020000000 x.2 = true → ¬a x.1.1 x.1.2)) → False

def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let c : Nat → Fin 24 := Fin.ofNat 24
  let a := fun x y => G.Adj (c x) (c y)
  let L := univ.filter fun v : Fin 24 => v.1 < 10
  let R := univ.filter fun v : Fin 24 => 10 ≤ v.1
  let fc := fun (v : Fin 24) S => (S.filter (G.Adj v)).card
  let eb := fun w x y : Nat => (x != y) && w.testBit (max x y * (max x y - 1) / 2 + min x y)
  let r := List.range; let g := fun k n => (r n).map (k + ·)
  let bk := [(2,8,11836064),(10,7,666115),(17,7,105120)]
  let fe := (g 2 8).map (1, ·) ++ (g 1 9).flatMap (fun u => (g 10 14).map (u, ·)) ++ (g 10 7).flatMap (fun u => (g 17 7).map (u, ·))
  let m := g 2 8 ++ [1]
  let sc : Equiv.Perm (Fin 24) → Nat := fun s => ((g 17 7 ++ g 10 7 ++ m).flatMap fun u => (g 10 7 ++ g 17 7 ++ m).flatMap fun v => let x := min u v; let y := max u v; if x < y && (x < 2 || (x < 10 && 10 ≤ y) || (x < 17 && 17 ≤ y)) then [(x, y)] else []).eraseDups.foldl (fun q p => 2 * q + if G.Adj (s (c p.1)) (s (c p.2)) then 1 else 0) 0
  (∀ S ⊆ L, ¬G.IsNClique 3 S) → (∀ S ⊆ R, ¬Gᶜ.IsNClique 4 S) → a 0 1 →
  (∀ i < 8, ¬a 0 (2 + i)) → (∀ i < 7, a 0 (10 + i) ∧ ¬a 0 (17 + i)) →
  (∀ v ∈ L, fc v L ≤ 4 ∧ fc v R ≤ 8 ∧ 7 ≤ G.degree v) →
  (∀ u ∈ R, 5 ≤ fc u R ∧ 2 ≤ fc u L ∧ fc u L ≤ 8 ∧ 8 ≤ G.degree u) →
  fc 1 (R.filter (G.Adj 0)) ≤ 3 →
  (∀ p ∈ bk, ∀ i j : Fin p.2.1, i < j → (a (p.1 + i.1) (p.1 + j.1) ↔ eb p.2.2 i.1 j.1 = true)) →
  (∀ s : Equiv.Perm (Fin 24), s 0 = 0 → s 1 = 1 → let t := fun x => (s (c x)).1
    (∀ p ∈ bk, (∀ i : Fin p.2.1, p.1 ≤ t (p.1 + i.1) ∧ t (p.1 + i.1) < p.1 + p.2.1) ∧
      ∀ i j : Fin p.2.1, eb p.2.2 i.1 j.1 = eb p.2.2 (t (p.1 + i.1) - p.1) (t (p.1 + j.1) - p.1)) →
    sc 1 ≤ sc s) →
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x2000010000000000008002000000000080000000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x800004000000000000000000000000020000000 x.2 = true → ¬a x.1.1 x.1.2)) → False

def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let c : Nat → Fin 24 := Fin.ofNat 24
  let a := fun x y => G.Adj (c x) (c y)
  let L := univ.filter fun v : Fin 24 => v.1 < 10
  let R := univ.filter fun v : Fin 24 => 10 ≤ v.1
  let fc := fun (v : Fin 24) S => (S.filter (G.Adj v)).card
  let eb := fun w x y : Nat => (x != y) && w.testBit (max x y * (max x y - 1) / 2 + min x y)
  let r := List.range; let g := fun k n => (r n).map (k + ·)
  let bk := [(2,8,11836064),(10,7,666115),(17,7,105120)]
  let fe := (g 2 8).map (1, ·) ++ (g 1 9).flatMap (fun u => (g 10 14).map (u, ·)) ++ (g 10 7).flatMap (fun u => (g 17 7).map (u, ·))
  let m := g 2 8 ++ [1]
  let sc : Equiv.Perm (Fin 24) → Nat := fun s => ((g 17 7 ++ g 10 7 ++ m).flatMap fun u => (g 10 7 ++ g 17 7 ++ m).flatMap fun v => let x := min u v; let y := max u v; if x < y && (x < 2 || (x < 10 && 10 ≤ y) || (x < 17 && 17 ≤ y)) then [(x, y)] else []).eraseDups.foldl (fun q p => 2 * q + if G.Adj (s (c p.1)) (s (c p.2)) then 1 else 0) 0
  (∀ S ⊆ L, ¬G.IsNClique 3 S) → (∀ S ⊆ R, ¬Gᶜ.IsNClique 4 S) → a 0 1 →
  (∀ i < 8, ¬a 0 (2 + i)) → (∀ i < 7, a 0 (10 + i) ∧ ¬a 0 (17 + i)) →
  (∀ v ∈ L, fc v L ≤ 4 ∧ fc v R ≤ 8 ∧ 7 ≤ G.degree v) →
  (∀ u ∈ R, 5 ≤ fc u R ∧ 2 ≤ fc u L ∧ fc u L ≤ 8 ∧ 8 ≤ G.degree u) →
  fc 1 (R.filter (G.Adj 0)) ≤ 3 →
  (∀ p ∈ bk, ∀ i j : Fin p.2.1, i < j → (a (p.1 + i.1) (p.1 + j.1) ↔ eb p.2.2 i.1 j.1 = true)) →
  (∀ s : Equiv.Perm (Fin 24), s 0 = 0 → s 1 = 1 → let t := fun x => (s (c x)).1
    (∀ p ∈ bk, (∀ i : Fin p.2.1, p.1 ≤ t (p.1 + i.1) ∧ t (p.1 + i.1) < p.1 + p.2.1) ∧
      ∀ i j : Fin p.2.1, eb p.2.2 i.1 j.1 = eb p.2.2 (t (p.1 + i.1) - p.1) (t (p.1 + j.1) - p.1)) →
    sc 1 ≤ sc s) →
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x10000000000000002000000000080000000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x2000000004000000000000000000000000000000000 x.2 = true → ¬a x.1.1 x.1.2)) → False

def H4 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let c : Nat → Fin 24 := Fin.ofNat 24
  let a := fun x y => G.Adj (c x) (c y)
  let L := univ.filter fun v : Fin 24 => v.1 < 10
  let R := univ.filter fun v : Fin 24 => 10 ≤ v.1
  let fc := fun (v : Fin 24) S => (S.filter (G.Adj v)).card
  let eb := fun w x y : Nat => (x != y) && w.testBit (max x y * (max x y - 1) / 2 + min x y)
  let r := List.range; let g := fun k n => (r n).map (k + ·)
  let bk := [(2,8,11836064),(10,7,666115),(17,7,105120)]
  let fe := (g 2 8).map (1, ·) ++ (g 1 9).flatMap (fun u => (g 10 14).map (u, ·)) ++ (g 10 7).flatMap (fun u => (g 17 7).map (u, ·))
  let m := g 2 8 ++ [1]
  let sc : Equiv.Perm (Fin 24) → Nat := fun s => ((g 17 7 ++ g 10 7 ++ m).flatMap fun u => (g 10 7 ++ g 17 7 ++ m).flatMap fun v => let x := min u v; let y := max u v; if x < y && (x < 2 || (x < 10 && 10 ≤ y) || (x < 17 && 17 ≤ y)) then [(x, y)] else []).eraseDups.foldl (fun q p => 2 * q + if G.Adj (s (c p.1)) (s (c p.2)) then 1 else 0) 0
  (∀ S ⊆ L, ¬G.IsNClique 3 S) → (∀ S ⊆ R, ¬Gᶜ.IsNClique 4 S) → a 0 1 →
  (∀ i < 8, ¬a 0 (2 + i)) → (∀ i < 7, a 0 (10 + i) ∧ ¬a 0 (17 + i)) →
  (∀ v ∈ L, fc v L ≤ 4 ∧ fc v R ≤ 8 ∧ 7 ≤ G.degree v) →
  (∀ u ∈ R, 5 ≤ fc u R ∧ 2 ≤ fc u L ∧ fc u L ≤ 8 ∧ 8 ≤ G.degree u) →
  fc 1 (R.filter (G.Adj 0)) ≤ 3 →
  (∀ p ∈ bk, ∀ i j : Fin p.2.1, i < j → (a (p.1 + i.1) (p.1 + j.1) ↔ eb p.2.2 i.1 j.1 = true)) →
  (∀ s : Equiv.Perm (Fin 24), s 0 = 0 → s 1 = 1 → let t := fun x => (s (c x)).1
    (∀ p ∈ bk, (∀ i : Fin p.2.1, p.1 ≤ t (p.1 + i.1) ∧ t (p.1 + i.1) < p.1 + p.2.1) ∧
      ∀ i j : Fin p.2.1, eb p.2.2 i.1 j.1 = eb p.2.2 (t (p.1 + i.1) - p.1) (t (p.1 + j.1) - p.1)) →
    sc 1 ≤ sc s) →
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x0 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x80000000000 x.2 = true → ¬a x.1.1 x.1.2)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  classical
  intro h1 h2 h3 h4 w hw G _ hK4 hI5 L R noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj
  simp only [List.mem_singleton] at hw; subst hw
  have hM : Model 666115 105120 G := mkModel 666115 105120 G hK4 hI5 noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj
  obtain ⟨σ0, hσ0_ok, hσ0_min⟩ := exists_lexmin_orbit hM
  let G' := G.comap σ0
  have hM' : Model 666115 105120 G' := Model_comap hM hσ0_ok
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PermOK 666115 105120 τ →
      scoreFromPerm G' 1 0 freeEdgesSym ≤ scoreFromPerm G' τ 0 freeEdgesSym := by
    intro τ hτ
    have h1 := hσ0_min τ hτ
    have hg1 : ∀ (xs : List (Nat × Nat)) (acc : Nat), scoreFromPerm G' 1 acc xs = scoreFromPerm G σ0 acc xs := by
      intro xs; induction xs with | nil => intro _; rfl | cons _ _ ih => intro _; simp only [scoreFromPerm]; exact ih _
    have hg2 : ∀ (xs : List (Nat × Nat)) (acc : Nat), scoreFromPerm G' τ acc xs = scoreFromPerm G (σ0 * τ) acc xs := by
      intro xs; induction xs with | nil => intro _; rfl | cons _ _ ih => intro _; simp only [scoreFromPerm]; exact ih _
    rw [hg1 freeEdgesSym 0, hg2 freeEdgesSym 0]; exact h1
  have hMinC : ∀ s : Equiv.Perm (Fin 24), s 0 = 0 → s 1 = 1 →
      (∀ p ∈ [(2,8,11836064),(10,7,666115),(17,7,105120)],
        (∀ i : Fin p.2.1, p.1 ≤ (s (Fin.ofNat 24 (p.1 + i.1))).1 ∧ (s (Fin.ofNat 24 (p.1 + i.1))).1 < p.1 + p.2.1) ∧
        ∀ i j : Fin p.2.1,
          ((i.1 != j.1) && p.2.2.testBit (max i.1 j.1 * (max i.1 j.1 - 1) / 2 + min i.1 j.1)) =
          ((((s (Fin.ofNat 24 (p.1 + i.1))).1 - p.1) != ((s (Fin.ofNat 24 (p.1 + j.1))).1 - p.1)) &&
            p.2.2.testBit (max ((s (Fin.ofNat 24 (p.1 + i.1))).1 - p.1) ((s (Fin.ofNat 24 (p.1 + j.1))).1 - p.1) *
              (max ((s (Fin.ofNat 24 (p.1 + i.1))).1 - p.1) ((s (Fin.ofNat 24 (p.1 + j.1))).1 - p.1) - 1) / 2 +
              min ((s (Fin.ofNat 24 (p.1 + i.1))).1 - p.1) ((s (Fin.ofNat 24 (p.1 + j.1))).1 - p.1)))) →
      scoreFromPerm G' 1 0 fsCanon ≤ scoreFromPerm G' s 0 fsCanon := by
    intro s hs0 hs1 hblk
    rw [fsCanon_eq]; exact hMin' s (permOK_of_compact hs0 hs1 hblk)
  by_cases he_1 : G'.Adj (vertex 3) (vertex 17)
  ·
    by_cases he_2 : G'.Adj (vertex 6) (vertex 17)
    ·
      by_cases he_3 : G'.Adj (vertex 10) (vertex 17)
      ·
        refine inl_1 hM' hMin' (by
          change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x4000000000002000000000080000000000 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x0 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
          have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x4000000000002000000000080000000000 y.2 = true → y.2 ∈ ([43, 85, 134] : List Nat) := by decide +kernel
          have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x0 y.2 = true → y.2 ∈ ([] : List Nat) := by decide +kernel
          intro x hx
          refine ⟨fun ht => ?_, fun ht => ?_⟩
          · have hm := htp x hx ht
            rcases List.mem_cons.mp hm with heq | hm
            · have hxy : x.1 = (3, 17) := by
                have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                exact hdet x hx heq
              rw [hxy]; exact he_1
            rcases List.mem_cons.mp hm with heq | hm
            · have hxy : x.1 = (6, 17) := by
                have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
                exact hdet x hx heq
              rw [hxy]; exact he_2
            rcases List.mem_cons.mp hm with heq | hm
            · have hxy : x.1 = (10, 17) := by
                have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 134 → y.1 = (10, 17) := by decide +kernel
                exact hdet x hx heq
              rw [hxy]; exact he_3
            cases hm
          · cases (htn x hx ht)
        )
      ·
        by_cases he_4 : G'.Adj (vertex 12) (vertex 17)
        ·
          by_cases he_5 : G'.Adj (vertex 15) (vertex 17)
          ·
            by_cases he_6 : G'.Adj (vertex 7) (vertex 17)
            ·
              by_cases he_7 : G'.Adj (vertex 2) (vertex 17)
              ·
                refine inl_4 hM' hMin' (by
                  change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x2000010000000000008002000000000080020000000 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x4000000000000000000000000000000000 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
                  have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x2000010000000000008002000000000080020000000 y.2 = true → y.2 ∈ ([43, 85, 148, 169, 99, 29] : List Nat) := by decide +kernel
                  have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x4000000000000000000000000000000000 y.2 = true → y.2 ∈ ([134] : List Nat) := by decide +kernel
                  intro x hx
                  refine ⟨fun ht => ?_, fun ht => ?_⟩
                  · have hm := htp x hx ht
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (3, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                        exact hdet x hx heq
                      rw [hxy]; exact he_1
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (6, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
                        exact hdet x hx heq
                      rw [hxy]; exact he_2
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (12, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 148 → y.1 = (12, 17) := by decide +kernel
                        exact hdet x hx heq
                      rw [hxy]; exact he_4
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (15, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 169 → y.1 = (15, 17) := by decide +kernel
                        exact hdet x hx heq
                      rw [hxy]; exact he_5
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (7, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 99 → y.1 = (7, 17) := by decide +kernel
                        exact hdet x hx heq
                      rw [hxy]; exact he_6
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (2, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                        exact hdet x hx heq
                      rw [hxy]; exact he_7
                    cases hm
                  · have hm := htn x hx ht
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (10, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 134 → y.1 = (10, 17) := by decide +kernel
                        exact hdet x hx heq
                      rw [hxy]; exact he_3
                    cases hm
                )
              ·
                by_cases he_8 : G'.Adj (vertex 13) (vertex 17)
                ·
                  refine h1 G' (Model.noK4 hM') (Model.noI5 hM') (Model.noTri hM') (Model.outR hM') (Model.adj01 hM')
                    (model_not0M hM')
                    (model_0AB hM')
                    (fun v hv => Model.degL hM' v (Finset.mem_filter.mp hv).2)
                    (fun u hu => Model.degR hM' u (Finset.mem_filter.mp hu).2)
                    (model_common01 hM')
                    (model_of_compact hM')
                    (fun s hs0 hs1 hblk => by dsimp only; rw [← scoreFromPerm_foldl_eq, ← scoreFromPerm_foldl_eq]; exact hMinC s hs0 hs1 hblk)
                    (by
                      have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x2000810000000000008002000000000080000000000 y.2 = true → y.2 ∈ ([43, 85, 148, 169, 99, 155] : List Nat) := by decide +kernel
                      have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x4000000000000000000000000020000000 y.2 = true → y.2 ∈ ([134, 29] : List Nat) := by decide +kernel
                      intro x hx
                      refine ⟨fun ht => ?_, fun ht => ?_⟩
                      · have hm := htp x hx ht
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (3, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_1
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (6, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_2
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (12, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 148 → y.1 = (12, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_4
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (15, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 169 → y.1 = (15, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_5
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (7, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 99 → y.1 = (7, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_6
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (13, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 155 → y.1 = (13, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_8
                        cases hm
                      · have hm := htn x hx ht
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (10, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 134 → y.1 = (10, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_3
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (2, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_7
                        cases hm
                    )
                ·
                  refine h2 G' (Model.noK4 hM') (Model.noI5 hM') (Model.noTri hM') (Model.outR hM') (Model.adj01 hM')
                    (model_not0M hM')
                    (model_0AB hM')
                    (fun v hv => Model.degL hM' v (Finset.mem_filter.mp hv).2)
                    (fun u hu => Model.degR hM' u (Finset.mem_filter.mp hu).2)
                    (model_common01 hM')
                    (model_of_compact hM')
                    (fun s hs0 hs1 hblk => by dsimp only; rw [← scoreFromPerm_foldl_eq, ← scoreFromPerm_foldl_eq]; exact hMinC s hs0 hs1 hblk)
                    (by
                      have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x2000010000000000008002000000000080000000000 y.2 = true → y.2 ∈ ([43, 85, 148, 169, 99] : List Nat) := by decide +kernel
                      have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x800004000000000000000000000000020000000 y.2 = true → y.2 ∈ ([134, 29, 155] : List Nat) := by decide +kernel
                      intro x hx
                      refine ⟨fun ht => ?_, fun ht => ?_⟩
                      · have hm := htp x hx ht
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (3, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_1
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (6, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_2
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (12, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 148 → y.1 = (12, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_4
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (15, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 169 → y.1 = (15, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_5
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (7, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 99 → y.1 = (7, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_6
                        cases hm
                      · have hm := htn x hx ht
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (10, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 134 → y.1 = (10, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_3
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (2, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_7
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (13, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 155 → y.1 = (13, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_8
                        cases hm
                    )
            ·
              refine inl_3 hM' hMin' (by
                change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x2000010000000000000002000000000080000000000 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x4000000008000000000000000000000000 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
                have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x2000010000000000000002000000000080000000000 y.2 = true → y.2 ∈ ([43, 85, 148, 169] : List Nat) := by decide +kernel
                have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x4000000008000000000000000000000000 y.2 = true → y.2 ∈ ([134, 99] : List Nat) := by decide +kernel
                intro x hx
                refine ⟨fun ht => ?_, fun ht => ?_⟩
                · have hm := htp x hx ht
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (3, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_1
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (6, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_2
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (12, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 148 → y.1 = (12, 17) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_4
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (15, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 169 → y.1 = (15, 17) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_5
                  cases hm
                · have hm := htn x hx ht
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (10, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 134 → y.1 = (10, 17) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_3
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (7, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 99 → y.1 = (7, 17) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_6
                  cases hm
              )
          ·
            refine h3 G' (Model.noK4 hM') (Model.noI5 hM') (Model.noTri hM') (Model.outR hM') (Model.adj01 hM')
              (model_not0M hM')
              (model_0AB hM')
              (fun v hv => Model.degL hM' v (Finset.mem_filter.mp hv).2)
              (fun u hu => Model.degR hM' u (Finset.mem_filter.mp hu).2)
              (model_common01 hM')
              (model_of_compact hM')
              (fun s hs0 hs1 hblk => by dsimp only; rw [← scoreFromPerm_foldl_eq, ← scoreFromPerm_foldl_eq]; exact hMinC s hs0 hs1 hblk)
              (by
                have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x10000000000000002000000000080000000000 y.2 = true → y.2 ∈ ([43, 85, 148] : List Nat) := by decide +kernel
                have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x2000000004000000000000000000000000000000000 y.2 = true → y.2 ∈ ([134, 169] : List Nat) := by decide +kernel
                intro x hx
                refine ⟨fun ht => ?_, fun ht => ?_⟩
                · have hm := htp x hx ht
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (3, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                      exact hdet x hx heq
                    dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_1
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (6, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
                      exact hdet x hx heq
                    dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_2
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (12, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 148 → y.1 = (12, 17) := by decide +kernel
                      exact hdet x hx heq
                    dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_4
                  cases hm
                · have hm := htn x hx ht
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (10, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 134 → y.1 = (10, 17) := by decide +kernel
                      exact hdet x hx heq
                    dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_3
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (15, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 169 → y.1 = (15, 17) := by decide +kernel
                      exact hdet x hx heq
                    dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_5
                  cases hm
              )
        ·
          refine inl_2 hM' hMin' (by
            change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x2000000000080000000000 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x10004000000000000000000000000000000000 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
            have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x2000000000080000000000 y.2 = true → y.2 ∈ ([43, 85] : List Nat) := by decide +kernel
            have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x10004000000000000000000000000000000000 y.2 = true → y.2 ∈ ([134, 148] : List Nat) := by decide +kernel
            intro x hx
            refine ⟨fun ht => ?_, fun ht => ?_⟩
            · have hm := htp x hx ht
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (3, 17) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_1
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (6, 17) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_2
              cases hm
            · have hm := htn x hx ht
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (10, 17) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 134 → y.1 = (10, 17) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_3
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (12, 17) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 148 → y.1 = (12, 17) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_4
              cases hm
          )
    ·
      refine inl_0 hM' hMin' (by
        change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x80000000000 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x2000000000000000000000 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
        have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x80000000000 y.2 = true → y.2 ∈ ([43] : List Nat) := by decide +kernel
        have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x2000000000000000000000 y.2 = true → y.2 ∈ ([85] : List Nat) := by decide +kernel
        intro x hx
        refine ⟨fun ht => ?_, fun ht => ?_⟩
        · have hm := htp x hx ht
          rcases List.mem_cons.mp hm with heq | hm
          · have hxy : x.1 = (3, 17) := by
              have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
              exact hdet x hx heq
            rw [hxy]; exact he_1
          cases hm
        · have hm := htn x hx ht
          rcases List.mem_cons.mp hm with heq | hm
          · have hxy : x.1 = (6, 17) := by
              have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
              exact hdet x hx heq
            rw [hxy]; exact he_2
          cases hm
      )
  ·
    refine h4 G' (Model.noK4 hM') (Model.noI5 hM') (Model.noTri hM') (Model.outR hM') (Model.adj01 hM')
      (model_not0M hM')
      (model_0AB hM')
      (fun v hv => Model.degL hM' v (Finset.mem_filter.mp hv).2)
      (fun u hu => Model.degR hM' u (Finset.mem_filter.mp hu).2)
      (model_common01 hM')
      (model_of_compact hM')
      (fun s hs0 hs1 hblk => by dsimp only; rw [← scoreFromPerm_foldl_eq, ← scoreFromPerm_foldl_eq]; exact hMinC s hs0 hs1 hblk)
      (by
        have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x0 y.2 = true → y.2 ∈ ([] : List Nat) := by decide +kernel
        have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x80000000000 y.2 = true → y.2 ∈ ([43] : List Nat) := by decide +kernel
        intro x hx
        refine ⟨fun ht => ?_, fun ht => ?_⟩
        · cases (htp x hx ht)
        · have hm := htn x hx ht
          rcases List.mem_cons.mp hm with heq | hm
          · have hxy : x.1 = (3, 17) := by
              have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
              exact hdet x hx heq
            dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_1
          cases hm
      )

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
