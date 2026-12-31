import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1

open Finset SimpleGraph
open private Model Model.noK4 Model.noI5 Model.noTri Model.outR Model.adj01 Model.degL Model.degR mkModel feCanon feCanon_eq fsCanon fsCanon_eq ofNat_eq_vertex model_of_compact permOK_of_compact compact_permOK scoreFromPerm_foldl_eq filter_01_card model_not0M model_0AB model_common01 exists_lexmin_orbit Model_comap PermOK scoreFromPerm freeEdgesSym freeEdgeList vertex refuteCubeTree_sound CTree from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_0 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 946323 1231648 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 946323 1231648 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x0 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x8000000000000000000000000000000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 6, 5], [0, 1, 2, 4, 3, 5, 6], [0, 1, 2, 4, 3, 6, 5], [0, 2, 1, 5, 6, 3, 4], [0, 2, 1, 5, 6, 4, 3], [0, 2, 1, 6, 5, 3, 4], [0, 2, 1, 6, 5, 4, 3]] [[0, 1, 2, 3, 4, 5, 6], [1, 0, 4, 3, 2, 6, 5]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)] [] [135] (CTree.leaf 3 3 7 63 5 4 [0x5c382000543820004c38200569350, 0x43e00000ee4] [0x4e122e905cd8b921ad]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_1 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 946323 1231648 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 946323 1231648 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x8000000000000000000000000000000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x100000000000000000000000000000000000000000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 6, 5], [0, 1, 2, 4, 3, 5, 6], [0, 1, 2, 4, 3, 6, 5], [0, 2, 1, 5, 6, 3, 4], [0, 2, 1, 5, 6, 4, 3], [0, 2, 1, 6, 5, 3, 4], [0, 2, 1, 6, 5, 4, 3]] [[0, 1, 2, 3, 4, 5, 6], [1, 0, 4, 3, 2, 6, 5]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)] [135] [176] (CTree.leaf 4 4 15 63 9 4 [0xaa4000007740003b28a00078063, 0xae400000ad400000ac400000aac, 0x58600000aec] [0x12a91043282043a110237402456202455024403a220a33]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_2 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 946323 1231648 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 946323 1231648 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x100000000008000000000000000000000080000000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x2000000000000000000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 6, 5], [0, 1, 2, 4, 3, 5, 6], [0, 1, 2, 4, 3, 6, 5], [0, 2, 1, 5, 6, 3, 4], [0, 2, 1, 5, 6, 4, 3], [0, 2, 1, 6, 5, 3, 4], [0, 2, 1, 6, 5, 4, 3]] [[0, 1, 2, 3, 4, 5, 6], [1, 0, 4, 3, 2, 6, 5]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)] [135, 176, 43] [85] (CTree.leaf 2 2 3 63 1 3 [0x2ae0000015d00000004] [0xe5]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_3 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 946323 1231648 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 946323 1231648 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x100000000008000000000002000000000080020000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x0 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 6, 5], [0, 1, 2, 4, 3, 5, 6], [0, 1, 2, 4, 3, 6, 5], [0, 2, 1, 5, 6, 3, 4], [0, 2, 1, 5, 6, 4, 3], [0, 2, 1, 6, 5, 3, 4], [0, 2, 1, 6, 5, 4, 3]] [[0, 1, 2, 3, 4, 5, 6], [1, 0, 4, 3, 2, 6, 5]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)] [135, 176, 43, 85, 29] [] (CTree.leaf 8 8 255 63 92 37 [0x5ec810005aa810005e6810005e2810, 0x56891000566910005a4910005e2910, 0x5a4618005e261800569310005aa910, 0x5aa718005e2718005aa61800566618, 0x5e652000526520005a4520005ec718, 0x5ec720005e6720005a4720005ec520, 0x5e692000526920005a4920005e2920, 0x569320005ec920005aa92000568920, 0x5aa628005e6628005a4628005e2628, 0x526828005a4828005e2828005ec628, 0x569328005ec828005aa828005e6828, 0x5e6838005a4838005e283800569330, 0x56934000569338005ec838005aa838, 0xb9062010b1062010a90620100569348, 0xb1882010a9882010b9462010b146201, 0xb1ca201099ca2010bd482010b988201, 0x99cc2010bd4a2010bc8a2010b9ca201, 0xbc8e2010bd4c2010bc8c2010b9cc201, 0xb20830109a083010bd642010bd24201, 0xaa4a30109a4a3010924a3010ba08301, 0x92503010ac8a3010ba4a3010b24a301, 0xbc923010bd503010ba503010b250301, 0xb4504010ac504010b20c40109a0c401, 0xb4e24010aca24010a4a240109ca2401, 0xb24e50109a4e5010924e5010b522401, 0xb44e5010ac4e50109c4e5010ba4e501, 0xbd125010bc925010b4ce50109c8e501, 0xb4e25010aca25010a4a250109ca2501, 0x924e6010bd645010bd245010b522501, 0x9a50601092506010ba4e60109a4e601, 0xbc9260109c926010ba506010b250601, 0xbc927010bd646010bd246010bd52601, 0xbd647010bd247010b4e270109ca2701, 0xb4e280109ca28010b51280109c92801, 0xbd249010bd648010bd248010b522801, 0x2c0000001c0000000c0bd64901, 0x7c0000006c0000005c0000003c, 0x22c00000144000001340000011c, 0x28c0000027c0000026400000244, 0x56c0000055c000005540000029c, 0x5940000058c0000057c00000574, 0x5cc000005c4000005b4000005a4, 0x6b4000006a4000006840000066c, 0x71400000704000006e4000006cc, 0x76c0000075c0000074400000734, 0xed000002ad0000015d] [0x5f009ea2a45f005eb6b5aa5e00b796a95e005d5e5f205d00959e97a02695008eb78f26012e412600b7969f9e00b79e9600b7b595969500b7b5959500b5b68e8e, 0x8d2c1d351e09401618801e0038363b4329144b780d1e001d1e611d006d6e6f2c3d00b6b53d380b3800b7960105567a00b6b5567a0b56009e5fa1a397009e5fa0, 0x226d0c60615a203e2b0141010096b7568a8b053403853e1c3e003c370c0c001227225a6d007071134b0060611313004c5a0c43005f263d7a38975d121f70718c, 0x8c8d08080096b701a5a6a75da86d3d263e42058c8d6b1d2b5b8889343e0042381542003d260c5c042b423e005f977a265d383d1e60434b012e3217820100b712, 0x950905048c8d88891d345b0900384a1f098d090062b4620043b78eb5b65d3d9a4b9b9c9d90689116929493680096b543994300b7b5984300957a2638494a4b1f, 0xa5a63e402f3132842f0003044a3e005e8eb5b6b796955d01a5a6a73ea808ab688facadaeafb0b1b2b3621d0c5c606104204a5b03010008955d0916401d0096b7, 0x955d1ea5a61d123d4205087c0900b5b60b2152080096b7955d014e546d2f1ea5a6081d0940393e1811385805010096b78048053e00b7969560614b20265b5f5c, 0x494a0a0a007e7f462d0644753c37240e365007090095017709602f1d381e7c7e7f1c2d7b0100b5b60b3a2b255a1e0096b7777a055c7c27083d1d0096b70174, 0x5d011a616020381e45170906631314723a220f5a823206005d1a616020384517091c1b063f13146c06000a067d470706001a0c063c3722240e530600061a0c0c, 0x380717320f6a3a140100b6414521070096b7955d011a064b265c050408407632040096b7b5955d011a616020067a055c5b2b2a65735232270f8782300600b595, 0x6321188523002293f040043b7b65d76089a4b9b169c83849d3381060038040741457029231459040001649518324b5c2604008eb5955d011a60064b8f265c04, 0xb58e057a04023088872b27523d0f8f0200b796b506057a04820f522b8802293f0200b796057a0401955d325c885516123011695229060096b701955164047a05, 0xb58e955d0104023806083a0f8f3d12601782321155010006023804952b15605c1714262e6608000238044145151e060096b70401050265762b25790200b796, 0x363b0d0300060208040a3a156017141c630a00b58e090806010f8f3d12601782114c278b312a670a00085d09000696021908000438060002b796050400015602, 0x83840a281033865075350100b5b6844531100b570a00b796b5b65605074570710b134d1f050004080206010a0741453d152560615a3c141c20274f8a8b340378, 0x506021c0200050601170100050860050003b5010f0300038e8f03000503084b030001060203181f64050008030609010405074145516470714b23142c1659, 0x301043a010001050614010001026301]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_4 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 946323 1231648 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 946323 1231648 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x100000000008000000000002000000000080000000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x60000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 6, 5], [0, 1, 2, 4, 3, 5, 6], [0, 1, 2, 4, 3, 6, 5], [0, 2, 1, 5, 6, 3, 4], [0, 2, 1, 5, 6, 4, 3], [0, 2, 1, 6, 5, 3, 4], [0, 2, 1, 6, 5, 4, 3]] [[0, 1, 2, 3, 4, 5, 6], [1, 0, 4, 3, 2, 6, 5]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)] [135, 176, 43, 85] [29, 30] (CTree.leaf 3 3 7 63 4 4 [0xaca22010a4a220109ca220100569310, 0xf6000000ee] [0x4e1235906ad8d52]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_5 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 946323 1231648 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 946323 1231648 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x100000000008000000000002000000000080040000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x8000000000000000020000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 6, 5], [0, 1, 2, 4, 3, 5, 6], [0, 1, 2, 4, 3, 6, 5], [0, 2, 1, 5, 6, 3, 4], [0, 2, 1, 5, 6, 4, 3], [0, 2, 1, 6, 5, 3, 4], [0, 2, 1, 6, 5, 4, 3]] [[0, 1, 2, 3, 4, 5, 6], [1, 0, 4, 3, 2, 6, 5]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)] [135, 176, 43, 85, 30] [29, 99] (CTree.leaf 3 3 7 63 3 4 [0x15d0000001c0000000c089ca201, 0x31e000000ee000002ad] [0x1ca644a90dc9]) (by decide) (by decide +kernel)

def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let c : Nat → Fin 24 := Fin.ofNat 24
  let a := fun x y => G.Adj (c x) (c y)
  let L := univ.filter fun v : Fin 24 => v.1 < 10
  let R := univ.filter fun v : Fin 24 => 10 ≤ v.1
  let fc := fun (v : Fin 24) S => (S.filter (G.Adj v)).card
  let eb := fun w x y : Nat => (x != y) && w.testBit (max x y * (max x y - 1) / 2 + min x y)
  let r := List.range; let g := fun k n => (r n).map (k + ·)
  let bk := [(2,8,11836064),(10,7,946323),(17,7,1231648)]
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
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x100040000008080000008002000000000080040000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x20000000 x.2 = true → ¬a x.1.1 x.1.2)) → False

def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let c : Nat → Fin 24 := Fin.ofNat 24
  let a := fun x y => G.Adj (c x) (c y)
  let L := univ.filter fun v : Fin 24 => v.1 < 10
  let R := univ.filter fun v : Fin 24 => 10 ≤ v.1
  let fc := fun (v : Fin 24) S => (S.filter (G.Adj v)).card
  let eb := fun w x y : Nat => (x != y) && w.testBit (max x y * (max x y - 1) / 2 + min x y)
  let r := List.range; let g := fun k n => (r n).map (k + ·)
  let bk := [(2,8,11836064),(10,7,946323),(17,7,1231648)]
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
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x100040000008000000008002000000000080040000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x80000000000000000000000020000000 x.2 = true → ¬a x.1.1 x.1.2)) → False

def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let c : Nat → Fin 24 := Fin.ofNat 24
  let a := fun x y => G.Adj (c x) (c y)
  let L := univ.filter fun v : Fin 24 => v.1 < 10
  let R := univ.filter fun v : Fin 24 => 10 ≤ v.1
  let fc := fun (v : Fin 24) S => (S.filter (G.Adj v)).card
  let eb := fun w x y : Nat => (x != y) && w.testBit (max x y * (max x y - 1) / 2 + min x y)
  let r := List.range; let g := fun k n => (r n).map (k + ·)
  let bk := [(2,8,11836064),(10,7,946323),(17,7,1231648)]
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
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x100000000008000000008002000000000080040000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x40000000000000000000000000000000020000000 x.2 = true → ¬a x.1.1 x.1.2)) → False

def H4 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let c : Nat → Fin 24 := Fin.ofNat 24
  let a := fun x y => G.Adj (c x) (c y)
  let L := univ.filter fun v : Fin 24 => v.1 < 10
  let R := univ.filter fun v : Fin 24 => 10 ≤ v.1
  let fc := fun (v : Fin 24) S => (S.filter (G.Adj v)).card
  let eb := fun w x y : Nat => (x != y) && w.testBit (max x y * (max x y - 1) / 2 + min x y)
  let r := List.range; let g := fun k n => (r n).map (k + ·)
  let bk := [(2,8,11836064),(10,7,946323),(17,7,1231648)]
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
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x100000000008000000000000000000000000000000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x80000000000 x.2 = true → ¬a x.1.1 x.1.2)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  classical
  intro h1 h2 h3 h4 w hw G _ hK4 hI5 L R noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj
  simp only [List.mem_singleton] at hw; subst hw
  have hM : Model 946323 1231648 G := mkModel 946323 1231648 G hK4 hI5 noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj
  obtain ⟨σ0, hσ0_ok, hσ0_min⟩ := exists_lexmin_orbit hM
  let G' := G.comap σ0
  have hM' : Model 946323 1231648 G' := Model_comap hM hσ0_ok
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PermOK 946323 1231648 τ →
      scoreFromPerm G' 1 0 freeEdgesSym ≤ scoreFromPerm G' τ 0 freeEdgesSym := by
    intro τ hτ
    have h1 := hσ0_min τ hτ
    have hg1 : ∀ (xs : List (Nat × Nat)) (acc : Nat), scoreFromPerm G' 1 acc xs = scoreFromPerm G σ0 acc xs := by
      intro xs; induction xs with | nil => intro _; rfl | cons _ _ ih => intro _; simp only [scoreFromPerm]; exact ih _
    have hg2 : ∀ (xs : List (Nat × Nat)) (acc : Nat), scoreFromPerm G' τ acc xs = scoreFromPerm G (σ0 * τ) acc xs := by
      intro xs; induction xs with | nil => intro _; rfl | cons _ _ ih => intro _; simp only [scoreFromPerm]; exact ih _
    rw [hg1 freeEdgesSym 0, hg2 freeEdgesSym 0]; exact h1
  have hMinC : ∀ s : Equiv.Perm (Fin 24), s 0 = 0 → s 1 = 1 →
      (∀ p ∈ [(2,8,11836064),(10,7,946323),(17,7,1231648)],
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
  by_cases he_1 : G'.Adj (vertex 10) (vertex 18)
  ·
    by_cases he_2 : G'.Adj (vertex 16) (vertex 17)
    ·
      by_cases he_3 : G'.Adj (vertex 3) (vertex 17)
      ·
        by_cases he_4 : G'.Adj (vertex 6) (vertex 17)
        ·
          by_cases he_5 : G'.Adj (vertex 2) (vertex 17)
          ·
            refine inl_3 hM' hMin' (by
              change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x100000000008000000000002000000000080020000000 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x0 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
              have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x100000000008000000000002000000000080020000000 y.2 = true → y.2 ∈ ([135, 176, 43, 85, 29] : List Nat) := by decide +kernel
              have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x0 y.2 = true → y.2 ∈ ([] : List Nat) := by decide +kernel
              intro x hx
              refine ⟨fun ht => ?_, fun ht => ?_⟩
              · have hm := htp x hx ht
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (10, 18) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 135 → y.1 = (10, 18) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_1
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (16, 17) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 176 → y.1 = (16, 17) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_2
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (3, 17) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_3
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (6, 17) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_4
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (2, 17) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_5
                cases hm
              · cases (htn x hx ht)
            )
          ·
            by_cases he_6 : G'.Adj (vertex 2) (vertex 18)
            ·
              by_cases he_7 : G'.Adj (vertex 7) (vertex 17)
              ·
                by_cases he_8 : G'.Adj (vertex 14) (vertex 17)
                ·
                  by_cases he_9 : G'.Adj (vertex 9) (vertex 17)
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
                        have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x100040000008080000008002000000000080040000000 y.2 = true → y.2 ∈ ([135, 176, 43, 85, 30, 99, 162, 127] : List Nat) := by decide +kernel
                        have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x20000000 y.2 = true → y.2 ∈ ([29] : List Nat) := by decide +kernel
                        intro x hx
                        refine ⟨fun ht => ?_, fun ht => ?_⟩
                        · have hm := htp x hx ht
                          rcases List.mem_cons.mp hm with heq | hm
                          · have hxy : x.1 = (10, 18) := by
                              have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 135 → y.1 = (10, 18) := by decide +kernel
                              exact hdet x hx heq
                            dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_1
                          rcases List.mem_cons.mp hm with heq | hm
                          · have hxy : x.1 = (16, 17) := by
                              have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 176 → y.1 = (16, 17) := by decide +kernel
                              exact hdet x hx heq
                            dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_2
                          rcases List.mem_cons.mp hm with heq | hm
                          · have hxy : x.1 = (3, 17) := by
                              have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                              exact hdet x hx heq
                            dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_3
                          rcases List.mem_cons.mp hm with heq | hm
                          · have hxy : x.1 = (6, 17) := by
                              have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
                              exact hdet x hx heq
                            dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_4
                          rcases List.mem_cons.mp hm with heq | hm
                          · have hxy : x.1 = (2, 18) := by
                              have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 30 → y.1 = (2, 18) := by decide +kernel
                              exact hdet x hx heq
                            dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_6
                          rcases List.mem_cons.mp hm with heq | hm
                          · have hxy : x.1 = (7, 17) := by
                              have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 99 → y.1 = (7, 17) := by decide +kernel
                              exact hdet x hx heq
                            dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_7
                          rcases List.mem_cons.mp hm with heq | hm
                          · have hxy : x.1 = (14, 17) := by
                              have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 162 → y.1 = (14, 17) := by decide +kernel
                              exact hdet x hx heq
                            dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_8
                          rcases List.mem_cons.mp hm with heq | hm
                          · have hxy : x.1 = (9, 17) := by
                              have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 127 → y.1 = (9, 17) := by decide +kernel
                              exact hdet x hx heq
                            dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_9
                          cases hm
                        · have hm := htn x hx ht
                          rcases List.mem_cons.mp hm with heq | hm
                          · have hxy : x.1 = (2, 17) := by
                              have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                              exact hdet x hx heq
                            dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_5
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
                        have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x100040000008000000008002000000000080040000000 y.2 = true → y.2 ∈ ([135, 176, 43, 85, 30, 99, 162] : List Nat) := by decide +kernel
                        have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x80000000000000000000000020000000 y.2 = true → y.2 ∈ ([29, 127] : List Nat) := by decide +kernel
                        intro x hx
                        refine ⟨fun ht => ?_, fun ht => ?_⟩
                        · have hm := htp x hx ht
                          rcases List.mem_cons.mp hm with heq | hm
                          · have hxy : x.1 = (10, 18) := by
                              have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 135 → y.1 = (10, 18) := by decide +kernel
                              exact hdet x hx heq
                            dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_1
                          rcases List.mem_cons.mp hm with heq | hm
                          · have hxy : x.1 = (16, 17) := by
                              have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 176 → y.1 = (16, 17) := by decide +kernel
                              exact hdet x hx heq
                            dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_2
                          rcases List.mem_cons.mp hm with heq | hm
                          · have hxy : x.1 = (3, 17) := by
                              have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                              exact hdet x hx heq
                            dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_3
                          rcases List.mem_cons.mp hm with heq | hm
                          · have hxy : x.1 = (6, 17) := by
                              have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
                              exact hdet x hx heq
                            dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_4
                          rcases List.mem_cons.mp hm with heq | hm
                          · have hxy : x.1 = (2, 18) := by
                              have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 30 → y.1 = (2, 18) := by decide +kernel
                              exact hdet x hx heq
                            dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_6
                          rcases List.mem_cons.mp hm with heq | hm
                          · have hxy : x.1 = (7, 17) := by
                              have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 99 → y.1 = (7, 17) := by decide +kernel
                              exact hdet x hx heq
                            dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_7
                          rcases List.mem_cons.mp hm with heq | hm
                          · have hxy : x.1 = (14, 17) := by
                              have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 162 → y.1 = (14, 17) := by decide +kernel
                              exact hdet x hx heq
                            dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_8
                          cases hm
                        · have hm := htn x hx ht
                          rcases List.mem_cons.mp hm with heq | hm
                          · have hxy : x.1 = (2, 17) := by
                              have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                              exact hdet x hx heq
                            dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_5
                          rcases List.mem_cons.mp hm with heq | hm
                          · have hxy : x.1 = (9, 17) := by
                              have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 127 → y.1 = (9, 17) := by decide +kernel
                              exact hdet x hx heq
                            dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_9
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
                      have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x100000000008000000008002000000000080040000000 y.2 = true → y.2 ∈ ([135, 176, 43, 85, 30, 99] : List Nat) := by decide +kernel
                      have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x40000000000000000000000000000000020000000 y.2 = true → y.2 ∈ ([29, 162] : List Nat) := by decide +kernel
                      intro x hx
                      refine ⟨fun ht => ?_, fun ht => ?_⟩
                      · have hm := htp x hx ht
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (10, 18) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 135 → y.1 = (10, 18) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_1
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (16, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 176 → y.1 = (16, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_2
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (3, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_3
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (6, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_4
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (2, 18) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 30 → y.1 = (2, 18) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_6
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (7, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 99 → y.1 = (7, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_7
                        cases hm
                      · have hm := htn x hx ht
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (2, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_5
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (14, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 162 → y.1 = (14, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_8
                        cases hm
                    )
              ·
                refine inl_5 hM' hMin' (by
                  change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x100000000008000000000002000000000080040000000 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x8000000000000000020000000 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
                  have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x100000000008000000000002000000000080040000000 y.2 = true → y.2 ∈ ([135, 176, 43, 85, 30] : List Nat) := by decide +kernel
                  have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x8000000000000000020000000 y.2 = true → y.2 ∈ ([29, 99] : List Nat) := by decide +kernel
                  intro x hx
                  refine ⟨fun ht => ?_, fun ht => ?_⟩
                  · have hm := htp x hx ht
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (10, 18) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 135 → y.1 = (10, 18) := by decide +kernel
                        exact hdet x hx heq
                      rw [hxy]; exact he_1
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (16, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 176 → y.1 = (16, 17) := by decide +kernel
                        exact hdet x hx heq
                      rw [hxy]; exact he_2
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (3, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                        exact hdet x hx heq
                      rw [hxy]; exact he_3
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (6, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
                        exact hdet x hx heq
                      rw [hxy]; exact he_4
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (2, 18) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 30 → y.1 = (2, 18) := by decide +kernel
                        exact hdet x hx heq
                      rw [hxy]; exact he_6
                    cases hm
                  · have hm := htn x hx ht
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (2, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                        exact hdet x hx heq
                      rw [hxy]; exact he_5
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (7, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 99 → y.1 = (7, 17) := by decide +kernel
                        exact hdet x hx heq
                      rw [hxy]; exact he_7
                    cases hm
                )
            ·
              refine inl_4 hM' hMin' (by
                change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x100000000008000000000002000000000080000000000 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x60000000 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
                have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x100000000008000000000002000000000080000000000 y.2 = true → y.2 ∈ ([135, 176, 43, 85] : List Nat) := by decide +kernel
                have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x60000000 y.2 = true → y.2 ∈ ([29, 30] : List Nat) := by decide +kernel
                intro x hx
                refine ⟨fun ht => ?_, fun ht => ?_⟩
                · have hm := htp x hx ht
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (10, 18) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 135 → y.1 = (10, 18) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_1
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (16, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 176 → y.1 = (16, 17) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_2
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (3, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_3
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (6, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_4
                  cases hm
                · have hm := htn x hx ht
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (2, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_5
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (2, 18) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 30 → y.1 = (2, 18) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_6
                  cases hm
              )
        ·
          refine inl_2 hM' hMin' (by
            change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x100000000008000000000000000000000080000000000 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x2000000000000000000000 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
            have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x100000000008000000000000000000000080000000000 y.2 = true → y.2 ∈ ([135, 176, 43] : List Nat) := by decide +kernel
            have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x2000000000000000000000 y.2 = true → y.2 ∈ ([85] : List Nat) := by decide +kernel
            intro x hx
            refine ⟨fun ht => ?_, fun ht => ?_⟩
            · have hm := htp x hx ht
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (10, 18) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 135 → y.1 = (10, 18) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_1
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (16, 17) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 176 → y.1 = (16, 17) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_2
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (3, 17) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_3
              cases hm
            · have hm := htn x hx ht
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (6, 17) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_4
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
            have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x100000000008000000000000000000000000000000000 y.2 = true → y.2 ∈ ([135, 176] : List Nat) := by decide +kernel
            have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x80000000000 y.2 = true → y.2 ∈ ([43] : List Nat) := by decide +kernel
            intro x hx
            refine ⟨fun ht => ?_, fun ht => ?_⟩
            · have hm := htp x hx ht
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (10, 18) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 135 → y.1 = (10, 18) := by decide +kernel
                  exact hdet x hx heq
                dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_1
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (16, 17) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 176 → y.1 = (16, 17) := by decide +kernel
                  exact hdet x hx heq
                dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_2
              cases hm
            · have hm := htn x hx ht
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (3, 17) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                  exact hdet x hx heq
                dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_3
              cases hm
          )
    ·
      refine inl_1 hM' hMin' (by
        change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x8000000000000000000000000000000000 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x100000000000000000000000000000000000000000000 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
        have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x8000000000000000000000000000000000 y.2 = true → y.2 ∈ ([135] : List Nat) := by decide +kernel
        have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x100000000000000000000000000000000000000000000 y.2 = true → y.2 ∈ ([176] : List Nat) := by decide +kernel
        intro x hx
        refine ⟨fun ht => ?_, fun ht => ?_⟩
        · have hm := htp x hx ht
          rcases List.mem_cons.mp hm with heq | hm
          · have hxy : x.1 = (10, 18) := by
              have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 135 → y.1 = (10, 18) := by decide +kernel
              exact hdet x hx heq
            rw [hxy]; exact he_1
          cases hm
        · have hm := htn x hx ht
          rcases List.mem_cons.mp hm with heq | hm
          · have hxy : x.1 = (16, 17) := by
              have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 176 → y.1 = (16, 17) := by decide +kernel
              exact hdet x hx heq
            rw [hxy]; exact he_2
          cases hm
      )
  ·
    refine inl_0 hM' hMin' (by
      change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x0 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x8000000000000000000000000000000000 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
      have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x0 y.2 = true → y.2 ∈ ([] : List Nat) := by decide +kernel
      have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x8000000000000000000000000000000000 y.2 = true → y.2 ∈ ([135] : List Nat) := by decide +kernel
      intro x hx
      refine ⟨fun ht => ?_, fun ht => ?_⟩
      · cases (htp x hx ht)
      · have hm := htn x hx ht
        rcases List.mem_cons.mp hm with heq | hm
        · have hxy : x.1 = (10, 18) := by
            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 135 → y.1 = (10, 18) := by decide +kernel
            exact hdet x hx heq
          rw [hxy]; exact he_1
        cases hm
    )

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
