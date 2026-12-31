import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1

open Finset SimpleGraph
open private Model Model.noK4 Model.noI5 Model.noTri Model.outR Model.adj01 Model.degL Model.degR mkModel feCanon feCanon_eq fsCanon fsCanon_eq ofNat_eq_vertex model_of_compact permOK_of_compact compact_permOK scoreFromPerm_foldl_eq filter_01_card model_not0M model_0AB model_common01 exists_lexmin_orbit Model_comap PermOK scoreFromPerm freeEdgesSym freeEdgeList vertex refuteCubeTree_sound CTree from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_0 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 944204 105120 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 105120 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x80000000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x2000000000000000000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 3, 2, 5, 4, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (2,1)] [43] [85] (CTree.leaf 2 2 3 63 1 3 [0x2ae0000015d00000004] [0xe5]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_1 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 944204 105120 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 105120 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x2000000000080020000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x0 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 3, 2, 5, 4, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (2,1)] [43, 85, 29] [] (CTree.leaf 9 9 511 63 154 51 [0x1c00f08b1803908b1803508b1800f08b, 0x1003918b1003518b1000f18b1c03908b, 0x5e4810005a481000564810005e2810, 0x5e291000568810005a681000526810, 0x5a691000526910005a491000564910, 0x5a461800564618005e261800568910, 0x5e271800568618005a661800526618, 0x526718005e4718005a471800564718, 0x5e4520005a45200056452000568718, 0x5e272000568520005a652000526520, 0x526720005e4720005a472000564720, 0x564920005e292000568720005a6720, 0x5a692000526920005e4920005a4920, 0x5a462800564628005e262800568920, 0x568628005a662800526628005e4628, 0x5e4828005a482800564828005e2828, 0x5e283800568828005a682800526828, 0x526838005e4838005a483800564838, 0xa1062010910620100568838005a6838, 0x91462010b9062010b1062010a906201, 0x9c862010b9462010a14620109946201, 0xbd462010bd062010bcc62010a486201, 0xb9882010a188201091882010bd86201, 0xa9ca2010a1ca201099ca201091ca201, 0xa48a20109c8a2010b9ca2010b1ca201, 0xa9cc2010a1cc201091cc2010bd8a201, 0xbd0c2010bccc2010b9cc2010b1cc201, 0xa48e20109c8e2010bd8c2010bd4c201, 0x92083010bdaa2010bda82010bd66201, 0xb2083010aa083010a20830109a08301, 0xbd883010bd483010bcc83010ba08301, 0xaa4a3010a24a30109a4a3010924a301, 0x92503010a48a3010ba4a3010b24a301, 0xb2503010aa503010a25030109a50301, 0xbd503010bd103010bcd03010ba50301, 0xbd523010bd123010bcd23010bd90301, 0xbdaa3010bda83010bd663010bd92301, 0xaa0c4010a20c40109a0c4010920c401, 0xbd8c4010bd4c4010bccc4010b20c401, 0xb4504010ac5040109c5040109450401, 0xb5224010ace24010a4a240109ca2401, 0x9a4e5010924e5010bdaa4010b562401, 0x944e5010b24e5010aa4e5010a24e501, 0x9c8e5010b44e5010a44e50109c4e501, 0xb54e5010b50e5010acce5010a48e501, 0xb5125010acd25010a49250109c92501, 0xa4a250109ca25010bd925010bd52501, 0xbd665010b5625010b5225010ace2501, 0xa24e60109a4e6010924e6010bdaa501, 0xa48e6010ba4e6010b24e6010aa4e601, 0xaa506010a25060109a5060109250601, 0xbd106010bcd06010ba506010b250601, 0xbd126010bcd26010bd906010bd50601, 0xbda86010bd666010bd926010bd52601, 0xb5127010bcd27010acd27010bdaa601, 0x9ca27010bd927010bd527010b552701, 0xb5627010b5227010ace27010a4a2701, 0x9c928010bdaa7010bda87010bd66701, 0xace28010a4a280109ca28010a492801, 0xbda88010bd668010b5628010b522801, 0xbdaa9010bda89010bd669010bdaa801, 0x2c000000240000001c0000000c, 0x640000005c000000540000003c, 0x9c0000008c0000007c0000006c, 0x1340000011c000000c4000000bc, 0x17c0000016c0000015400000144, 0x1c4000001ac000001940000018c, 0x204000001f4000001dc000001d4, 0x55400000364000003540000033c, 0x5840000057c0000056c0000055c, 0x5bc000005b4000005a400000594, 0x5ec000005d4000005cc000005c4, 0x2ad0000015d0000061400000604, 0xed] [0x8c2762a0063c4a4a10448262d178cc694f1b23c763d14000c460f467002492344b382c89004962515638024b123531c206a0049629120048e48f57a8024b2388c4a220092c922311, 0x64624e007ac8cd422939097ac07b090389a4e1e8f81a60001eb23353057e247b269381c3d1f035270044a4ac708224131650a8e2f198d33a37148e8884718609024c008f4563000, 0x18339aaa43e26938005daf04a9a003d647247b3dc38f9483e82efc3e00225256384112098b1a946a14f49940c08a49cba501587d349c3d1f0347a0031e25250822413168bc66351c, 0x894958e10448262d17351422a4706174a000894958ef591c90f410448262c6a8a49cba501587d389b529ec622a0b875c8ab7e09976f77d3e4a000894958e6a8a49ca07a082241316, 0x5a001c0e12427800c791c59124041071c0e14e3b5dca01f128462d5a27000f57b0fd5ec1248f9d89c0044a4ac77ac8e4810448262d178a91c18407f19896827e871ecf87dbe41800, 0x81bddf2fa7e87104248bc66351e8e920de0d2a9ed4ca4180885caa2a8024b12281a8181041090f4ce18a6cf6f348b58365b19a39a61a3d801690683c0c012591ad208b4004964703, 0x8f3a9d71d4f070aa70069bcf623168c556550031e4b12281a8181041090f48904c594ca4183c9aa9019b111e1b3d801eb239231e2525283f8cc1044824d47a06271d4eb4f45a1308, 0x31e4b120822413168bc66340c8dc9c180063c4a4a6a28030208904c5a2f198d15456478f474dea6180a444aa06000542318aacde0063c4a4b2335140187a0822413168bc66349c, 0x521ce0008948cd40c27a245e322a87128594684816813a25470176c97000f551285ec505738c4abd5689c5aa52a801eb1189a8942f6163895a2e12a957c262800249232e13c2c4f, 0x3030d91b85cb08008ab40112919a8184f448bc64550e1c0f47b40a41360d45b4036a60033d141a4d800185635869200006348dc0b40800186c2b86cf600061b5a20a3d000b011, 0x50220fc7e000313ea5051c4e66d2684816cd76a20f60d3f2b400ad12ac0582d6e0ccfcca0d1f8012491ac458b0132e066c34281d5a008948cd40c27a245e322a870b8a63a2555a5c, 0x5b8b05cb06d094667f65820fc00588944eb719b110c1b5b80018ae76b341a90442b8000b398455cae002b9622513ac16e4919b715c00160b960da1290866b857001d80a3984816cd, 0x44a4923350309e89178c8aa1c51284e07a3f1ec020a389cc16f046b481acf4501d5a0092c92467a3d831def1059b8b29000a2da00800802492356830f67e57048e66e2c845200d, 0x7bbe5f4ad3a255faff80404a46d6cb5da2110c31526942ca3442b11294432676803c420028a281c510044a4923350309e89178c8aa1c0ba3124942c40830116c2000c3c2922c1e52, 0xd02000c78b295406a4e300a2008948c184f352245e322a870b82128a98b28d0588400744a945281d0b9a18a11288003c18631a4245100449eb23921a8184f448bc64550e289429a, 0x51c4da4d910cc265b2606c100063c8e25258b030d4a0522941630391ccdc4e7935414ec439441027550b9c21c48011888f0d82000f59248daaf2061a978f63e07106086a04cac6b, 0x384c247308829e4d57621c66d40da191e9e0e01c00f37a0d4260063c924716061a93e0a399b49a1205bcdaced440cda60742a393c1c038018f168bc60191f9048410ce18a7d46f3, 0x8984c571e5610034a51888d7407000c044b90d001eb1189bd8186a50a893408099d03e507187922590904c004023988260088c4d44a17038458080031e460c3545a2f182382142a2, 0x89820aa2b03801eb1189bd810ac1909034a51888d74080031c184f3511051178c8440112918309e6a038bc64a151154881c4e94c8e40381f8da11053300e007ac44184f3501c88f6, 0x2981c9e2b1229c420088bd64724038309e6a7b44df0557c8adf6a761091fcfd09a10161a608886e3e4c07c00231c26434009248ca616329b870130049625110613cd42103c723411, 0x89a8388c6885c980091c4a4a078dc68d40c2787c502308870980b3982918010080247129281e371a0f845027a3507018f078a3414904d9601a7b260018f178c88c0123061a83e1c, 0x3c6e346a0613c3e2811844386d6cb5c308d49964040336064ac8a0700801238949402078dc68d40c2787c502310a8942110e3a5a0330cba0ac0201002471292884027403c6e341f, 0x49516570193801238949442013a1a8184f0f8a144a103c6e34110e29d84fe7e8086e1749250304d5eb49b0bf129099ee80c8ccfe4d003d647247bbe9f24d0048e2525260840274, 0x7c8ac04fb2e99810fe0d3f58284110dc7c9803800020c279a856242e808012589492460c279a80f1b8d07c501c0888446013a1352a4c0105d24942c0783069693609c0635b3c1c01, 0x449e45e11002d18f258b414123d2984401230613cd40714070a60208910349d03800026a23900ba1a0048c020c3501c38530112cb48d69060220088bd64724008309e6a7b44df055, 0x2a0fc1cc1579d4442d5284c01117ac8e48010613cd4d70d87c38f689be0aaf915809f65d33021fc377eb05083f0f800186b009a822534a008aa5a25860dc0e67869d4440f8022411, 0xc3642e5837044aa6a22139181b0048c020c279a83e19098a0385349158041b2d12db2182c83914440d274260088bd64724008309e6a7b44df0557c8ac04fb2e99810e07f04dfa84, 0x180c01117ac8e48010613cd4130d871ed137c155f22b013ecba66043f9fa841fb0444371f26026000083022534995c045a25861b2172c06d3a1a4622c1e1b0003002530112cb493, 0x2abe456027d974cc087f0e1fac1420886e3e4c004000c0384cd8d800844a6022d12c30940b9b4069d0d341a20f018024a0c0094c044b2d01c26d80c2502e6d2c844aa6c35111a0d1, 0xf39c260006119dca0228a9caa11683000e6739153e2917288180001044100001c9002360380005129294d041001800032491858040088bd64724350309e010384db0030e3da26f8, 0xa0024b127ac8e48890814c6cf1469143ce47bbe5a4fa0c3f02c009284418130494c7abb5e0588c1e3c0a942a21284c00e6739143a77148b944160004c8ce7228751813003c51a45, 0x5932c8605002d8c81507801eb1292c92467d0884c8e7915a85449a7b3ddf2fa7e0588c890814c6c6963361b20b0ba312458228504ab6320cc0a0f6d22c580659b288405002d4c614, 0x890091210299e4642402818000202a9c0a0089495eb2491844fa1323a24f2101594d42a24d0d82cf67b919f2fa7e01430934a1643a17059a18ad16b83c4ab531850660e6e2285806, 0x814d423651268725a050f8e66005929e00f00490112589008020644840a6a11b28934392d039e20a1f114c00e00490112589008020644840a6a11b28934392d0fc1646308380125, 0x68ec08ca020000608039000ca208bc47ebf5f0f04e9808802252501490100144840a63603285449a1c9681cc81603ddef11f82d7c7212aa0bc3306b2c2200920224b12010040c89, 0x8949015102eab2130a85c321b0e87834000b9244a100b0001c110305800100750a89340a0049624070400c02401ca240c0e2d04142a261044143e079c4e6bd5f82c242578334bea9, 0x84a2488db4739840483b018000803a9454a3189bd56bb1301400040281000089281414060691c1809278c81ca5150c5be05000224a04028280c0d23830124f190c052de070000e0b, 0x521242e9a4b1d58a19100d58802000100601648e457142781800080080c0e048949404a5518a80a84648e576bc4d0995eab1a3a00c410825cec4f1d0ad86e7730803a92028001602, 0x8e40200010280400010112a04000040604010347224649989f27010000a020100010071480860aa112f04ea4150c5ba02000100203010200e0514a1192390339dca1e151e12694, 0x100403]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_2 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 944204 105120 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 105120 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x2000000000080000000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x8000000000000000020000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 3, 2, 5, 4, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (2,1)] [43, 85] [29, 99] (CTree.leaf 3 3 7 63 3 4 [0x15d0000001c0000000c089ca201, 0x31e000000ee000002ad] [0x1ca644a90dc9]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_3 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 944204 105120 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 105120 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x20000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x80000000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 3, 2, 5, 4, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (2,1)] [29] [43] (CTree.leaf 2 2 3 63 1 3 [0xed0000015e00000224] [0xb5]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_4 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 944204 105120 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 105120 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x0 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x200080020000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 3, 2, 5, 4, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (2,1)] [] [43, 29, 57] (CTree.leaf 2 3 7 63 1 4 [0x1ce000000ee0000015e08906201] [0x3509]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_5 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 944204 105120 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 105120 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x200000000000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x800000080020000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 3, 2, 5, 4, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (2,1)] [57] [43, 29, 71] (CTree.leaf 2 3 7 63 1 4 [0x23e000000ee0000015e08946201] [0x3509]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_6 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 944204 105120 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 105120 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x800200000000000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x80000000000000000000080020000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 3, 2, 5, 4, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (2,1)] [57, 71] [43, 29, 127] (CTree.leaf 7 7 127 63 42 22 [0x5a691000526910005a491000564910, 0x526618005a46180056461800568910, 0x9c462010944620100568618005a6618, 0x89cc2010b4462010ac462010a446201, 0xb44c2010ac4c2010a44c20109c4c201, 0x9c5230108a503010ace220109ca2201, 0x9ca23010b4523010ac523010a452301, 0xb5623010b5223010ace23010a4a2301, 0xb4526010ac526010a45260109c52601, 0xb5226010ace26010a4a260109ca2601, 0x24000000140ace29010b562601, 0x124000000640000005400000044, 0x174000001640000014c0000013c, 0x1cc000001ac0000019400000184, 0x58c0000057400000564000001d4, 0xee0000015e000005b4000005ac, 0x3fe0000023d000001cd] [0x1a25785523832c00ae1105cac02b7ec56ab004212b58ac0317ead5806300810010d83462020c260cd8008309832600203f60c580080fd830, 0x54610ac1089426242429b403c9820c2c9805a09f0200b60437ab402d2f05e2d00b4bc176b403f865cb808701d2d010d5b180fd0985464f9d, 0x86adf81327ce8d5e1c1a4285410101018c37e3c4274a4451a403808b0e90a0402016817c0402b630e03f3c7060a5ea439b1e1078086c603f, 0x205c2b70a008170ad8280630d8350a001c02a1000286c5182001c2020a080038058380044c20306000c36288200030189204009810202031, 0x8205021808002fd001001c181120400162a008006fe00c06001c0624438002c530500102b908002c362e0280]) (by decide) (by decide +kernel)

def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let c : Nat → Fin 24 := Fin.ofNat 24
  let a := fun x y => G.Adj (c x) (c y)
  let L := univ.filter fun v : Fin 24 => v.1 < 10
  let R := univ.filter fun v : Fin 24 => 10 ≤ v.1
  let fc := fun (v : Fin 24) S => (S.filter (G.Adj v)).card
  let eb := fun w x y : Nat => (x != y) && w.testBit (max x y * (max x y - 1) / 2 + min x y)
  let r := List.range; let g := fun k n => (r n).map (k + ·)
  let bk := [(2,8,11836064),(10,7,944204),(17,7,105120)]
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
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x40000000080000008002000000000080000000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x20000000 x.2 = true → ¬a x.1.1 x.1.2)) → False

def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let c : Nat → Fin 24 := Fin.ofNat 24
  let a := fun x y => G.Adj (c x) (c y)
  let L := univ.filter fun v : Fin 24 => v.1 < 10
  let R := univ.filter fun v : Fin 24 => 10 ≤ v.1
  let fc := fun (v : Fin 24) S => (S.filter (G.Adj v)).card
  let eb := fun w x y : Nat => (x != y) && w.testBit (max x y * (max x y - 1) / 2 + min x y)
  let r := List.range; let g := fun k n => (r n).map (k + ·)
  let bk := [(2,8,11836064),(10,7,944204),(17,7,105120)]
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
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x80000008002000000000080000000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x40000000000000000000000000000000020000000 x.2 = true → ¬a x.1.1 x.1.2)) → False

def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let c : Nat → Fin 24 := Fin.ofNat 24
  let a := fun x y => G.Adj (c x) (c y)
  let L := univ.filter fun v : Fin 24 => v.1 < 10
  let R := univ.filter fun v : Fin 24 => 10 ≤ v.1
  let fc := fun (v : Fin 24) S => (S.filter (G.Adj v)).card
  let eb := fun w x y : Nat => (x != y) && w.testBit (max x y * (max x y - 1) / 2 + min x y)
  let r := List.range; let g := fun k n => (r n).map (k + ·)
  let bk := [(2,8,11836064),(10,7,944204),(17,7,105120)]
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
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x8002000000000080000000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x80000000000000000000000020000000 x.2 = true → ¬a x.1.1 x.1.2)) → False

def H4 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let c : Nat → Fin 24 := Fin.ofNat 24
  let a := fun x y => G.Adj (c x) (c y)
  let L := univ.filter fun v : Fin 24 => v.1 < 10
  let R := univ.filter fun v : Fin 24 => 10 ≤ v.1
  let fc := fun (v : Fin 24) S => (S.filter (G.Adj v)).card
  let eb := fun w x y : Nat => (x != y) && w.testBit (max x y * (max x y - 1) / 2 + min x y)
  let r := List.range; let g := fun k n => (r n).map (k + ·)
  let bk := [(2,8,11836064),(10,7,944204),(17,7,105120)]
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
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x80000000000000800200000000000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x80020000000 x.2 = true → ¬a x.1.1 x.1.2)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
  classical
  intro h1 h2 h3 h4 w hw G _ hK4 hI5 L R noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj
  simp only [List.mem_singleton] at hw; subst hw
  have hM : Model 944204 105120 G := mkModel 944204 105120 G hK4 hI5 noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj
  obtain ⟨σ0, hσ0_ok, hσ0_min⟩ := exists_lexmin_orbit hM
  let G' := G.comap σ0
  have hM' : Model 944204 105120 G' := Model_comap hM hσ0_ok
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 105120 τ →
      scoreFromPerm G' 1 0 freeEdgesSym ≤ scoreFromPerm G' τ 0 freeEdgesSym := by
    intro τ hτ
    have h1 := hσ0_min τ hτ
    have hg1 : ∀ (xs : List (Nat × Nat)) (acc : Nat), scoreFromPerm G' 1 acc xs = scoreFromPerm G σ0 acc xs := by
      intro xs; induction xs with | nil => intro _; rfl | cons _ _ ih => intro _; simp only [scoreFromPerm]; exact ih _
    have hg2 : ∀ (xs : List (Nat × Nat)) (acc : Nat), scoreFromPerm G' τ acc xs = scoreFromPerm G (σ0 * τ) acc xs := by
      intro xs; induction xs with | nil => intro _; rfl | cons _ _ ih => intro _; simp only [scoreFromPerm]; exact ih _
    rw [hg1 freeEdgesSym 0, hg2 freeEdgesSym 0]; exact h1
  have hMinC : ∀ s : Equiv.Perm (Fin 24), s 0 = 0 → s 1 = 1 →
      (∀ p ∈ [(2,8,11836064),(10,7,944204),(17,7,105120)],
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
      by_cases he_3 : G'.Adj (vertex 2) (vertex 17)
      ·
        refine inl_1 hM' hMin' (by
          change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x2000000000080020000000 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x0 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
          have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x2000000000080020000000 y.2 = true → y.2 ∈ ([43, 85, 29] : List Nat) := by decide +kernel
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
            · have hxy : x.1 = (2, 17) := by
                have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                exact hdet x hx heq
              rw [hxy]; exact he_3
            cases hm
          · cases (htn x hx ht)
        )
      ·
        by_cases he_4 : G'.Adj (vertex 7) (vertex 17)
        ·
          by_cases he_5 : G'.Adj (vertex 9) (vertex 17)
          ·
            by_cases he_6 : G'.Adj (vertex 14) (vertex 17)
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
                  have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x40000000080000008002000000000080000000000 y.2 = true → y.2 ∈ ([43, 85, 99, 127, 162] : List Nat) := by decide +kernel
                  have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x20000000 y.2 = true → y.2 ∈ ([29] : List Nat) := by decide +kernel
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
                    · have hxy : x.1 = (7, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 99 → y.1 = (7, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_4
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (9, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 127 → y.1 = (9, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_5
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (14, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 162 → y.1 = (14, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_6
                    cases hm
                  · have hm := htn x hx ht
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (2, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_3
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
                  have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x80000008002000000000080000000000 y.2 = true → y.2 ∈ ([43, 85, 99, 127] : List Nat) := by decide +kernel
                  have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x40000000000000000000000000000000020000000 y.2 = true → y.2 ∈ ([29, 162] : List Nat) := by decide +kernel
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
                    · have hxy : x.1 = (7, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 99 → y.1 = (7, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_4
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (9, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 127 → y.1 = (9, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_5
                    cases hm
                  · have hm := htn x hx ht
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (2, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_3
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (14, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 162 → y.1 = (14, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_6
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
                have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x8002000000000080000000000 y.2 = true → y.2 ∈ ([43, 85, 99] : List Nat) := by decide +kernel
                have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x80000000000000000000000020000000 y.2 = true → y.2 ∈ ([29, 127] : List Nat) := by decide +kernel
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
                  · have hxy : x.1 = (7, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 99 → y.1 = (7, 17) := by decide +kernel
                      exact hdet x hx heq
                    dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_4
                  cases hm
                · have hm := htn x hx ht
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (2, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                      exact hdet x hx heq
                    dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_3
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (9, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 127 → y.1 = (9, 17) := by decide +kernel
                      exact hdet x hx heq
                    dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_5
                  cases hm
              )
        ·
          refine inl_2 hM' hMin' (by
            change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x2000000000080000000000 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x8000000000000000020000000 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
            have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x2000000000080000000000 y.2 = true → y.2 ∈ ([43, 85] : List Nat) := by decide +kernel
            have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x8000000000000000020000000 y.2 = true → y.2 ∈ ([29, 99] : List Nat) := by decide +kernel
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
              · have hxy : x.1 = (2, 17) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_3
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (7, 17) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 99 → y.1 = (7, 17) := by decide +kernel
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
    by_cases he_7 : G'.Adj (vertex 2) (vertex 17)
    ·
      refine inl_3 hM' hMin' (by
        change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x20000000 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x80000000000 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
        have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x20000000 y.2 = true → y.2 ∈ ([29] : List Nat) := by decide +kernel
        have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x80000000000 y.2 = true → y.2 ∈ ([43] : List Nat) := by decide +kernel
        intro x hx
        refine ⟨fun ht => ?_, fun ht => ?_⟩
        · have hm := htp x hx ht
          rcases List.mem_cons.mp hm with heq | hm
          · have hxy : x.1 = (2, 17) := by
              have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
              exact hdet x hx heq
            rw [hxy]; exact he_7
          cases hm
        · have hm := htn x hx ht
          rcases List.mem_cons.mp hm with heq | hm
          · have hxy : x.1 = (3, 17) := by
              have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
              exact hdet x hx heq
            rw [hxy]; exact he_1
          cases hm
      )
    ·
      by_cases he_8 : G'.Adj (vertex 4) (vertex 17)
      ·
        by_cases he_9 : G'.Adj (vertex 5) (vertex 17)
        ·
          by_cases he_10 : G'.Adj (vertex 9) (vertex 17)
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
                have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x80000000000000800200000000000000 y.2 = true → y.2 ∈ ([57, 71, 127] : List Nat) := by decide +kernel
                have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x80020000000 y.2 = true → y.2 ∈ ([43, 29] : List Nat) := by decide +kernel
                intro x hx
                refine ⟨fun ht => ?_, fun ht => ?_⟩
                · have hm := htp x hx ht
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (4, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 57 → y.1 = (4, 17) := by decide +kernel
                      exact hdet x hx heq
                    dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_8
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (5, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 71 → y.1 = (5, 17) := by decide +kernel
                      exact hdet x hx heq
                    dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_9
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (9, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 127 → y.1 = (9, 17) := by decide +kernel
                      exact hdet x hx heq
                    dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_10
                  cases hm
                · have hm := htn x hx ht
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (3, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                      exact hdet x hx heq
                    dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_1
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (2, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                      exact hdet x hx heq
                    dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_7
                  cases hm
              )
          ·
            refine inl_6 hM' hMin' (by
              change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x800200000000000000 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x80000000000000000000080020000000 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
              have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x800200000000000000 y.2 = true → y.2 ∈ ([57, 71] : List Nat) := by decide +kernel
              have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x80000000000000000000080020000000 y.2 = true → y.2 ∈ ([43, 29, 127] : List Nat) := by decide +kernel
              intro x hx
              refine ⟨fun ht => ?_, fun ht => ?_⟩
              · have hm := htp x hx ht
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (4, 17) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 57 → y.1 = (4, 17) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_8
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (5, 17) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 71 → y.1 = (5, 17) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_9
                cases hm
              · have hm := htn x hx ht
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (3, 17) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_1
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (2, 17) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_7
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (9, 17) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 127 → y.1 = (9, 17) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_10
                cases hm
            )
        ·
          refine inl_5 hM' hMin' (by
            change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x200000000000000 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x800000080020000000 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
            have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x200000000000000 y.2 = true → y.2 ∈ ([57] : List Nat) := by decide +kernel
            have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x800000080020000000 y.2 = true → y.2 ∈ ([43, 29, 71] : List Nat) := by decide +kernel
            intro x hx
            refine ⟨fun ht => ?_, fun ht => ?_⟩
            · have hm := htp x hx ht
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (4, 17) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 57 → y.1 = (4, 17) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_8
              cases hm
            · have hm := htn x hx ht
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (3, 17) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_1
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (2, 17) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_7
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (5, 17) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 71 → y.1 = (5, 17) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_9
              cases hm
          )
      ·
        refine inl_4 hM' hMin' (by
          change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x0 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x200080020000000 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
          have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x0 y.2 = true → y.2 ∈ ([] : List Nat) := by decide +kernel
          have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x200080020000000 y.2 = true → y.2 ∈ ([43, 29, 57] : List Nat) := by decide +kernel
          intro x hx
          refine ⟨fun ht => ?_, fun ht => ?_⟩
          · cases (htp x hx ht)
          · have hm := htn x hx ht
            rcases List.mem_cons.mp hm with heq | hm
            · have hxy : x.1 = (3, 17) := by
                have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                exact hdet x hx heq
              rw [hxy]; exact he_1
            rcases List.mem_cons.mp hm with heq | hm
            · have hxy : x.1 = (2, 17) := by
                have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                exact hdet x hx heq
              rw [hxy]; exact he_7
            rcases List.mem_cons.mp hm with heq | hm
            · have hxy : x.1 = (4, 17) := by
                have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 57 → y.1 = (4, 17) := by decide +kernel
                exact hdet x hx heq
              rw [hxy]; exact he_8
            cases hm
        )

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
