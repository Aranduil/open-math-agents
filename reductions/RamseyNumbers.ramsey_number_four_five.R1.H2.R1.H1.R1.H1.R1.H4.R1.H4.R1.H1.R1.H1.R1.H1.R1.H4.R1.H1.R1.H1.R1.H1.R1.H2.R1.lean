import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Finset SimpleGraph
open private Model Model.noK4 Model.noI5 Model.noTri Model.outR Model.adj01 Model.degL Model.degR mkModel feCanon feCanon_eq fsCanon fsCanon_eq ofNat_eq_vertex model_of_compact permOK_of_compact compact_permOK scoreFromPerm_foldl_eq filter_01_card model_not0M model_0AB model_common01 exists_lexmin_orbit Model_comap PermOK scoreFromPerm freeEdgesSym freeEdgeList vertex refuteCubeTree_sound CTree from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_0 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 944204 1264416 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 1264416 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x400100000800000080020000000000803c0000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x20000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 4, 3, 2, 6, 5], [0, 3, 5, 1, 6, 2, 4], [0, 3, 6, 1, 5, 4, 2]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3)] [43, 85, 30, 32, 99, 148, 162, 127, 31, 33] [29] (CTree.leaf 2 3 7 63 1 4 [0x10d000000fd0000010500569310] [0x3509]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_1 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 944204 1264416 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 1264416 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x400100000800000080020000000000805c0000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x220000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 4, 3, 2, 6, 5], [0, 3, 5, 1, 6, 2, 4], [0, 3, 6, 1, 5, 4, 2]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3)] [43, 85, 30, 32, 99, 148, 162, 127, 31, 34] [29, 33] (CTree.leaf 3 3 7 63 2 4 [0xf5000000ee0bd62201005ed210, 0x1150000010e] [0x32848ad2]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_2 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 944204 1264416 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 1264416 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x400100000800000080020000000000801c0000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0xe20000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 4, 3, 2, 6, 5], [0, 3, 5, 1, 6, 2, 4], [0, 3, 6, 1, 5, 4, 2]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3)] [43, 85, 30, 32, 99, 148, 162, 127, 31] [29, 33, 34, 35] (CTree.leaf 2 3 7 63 1 4 [0x11e0000010e000000ee0bd62201] [0x2709]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_3 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 944204 1264416 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 1264416 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x400100000800000080020000000000809c0000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x800000000620000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 4, 3, 2, 6, 5], [0, 3, 5, 1, 6, 2, 4], [0, 3, 6, 1, 5, 4, 2]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3)] [43, 85, 30, 32, 99, 148, 162, 127, 31, 35] [29, 33, 34, 71] (CTree.leaf 6 6 63 63 19 19 [0x568520005a452000526810005e4810, 0x566920005ec72000566720005aa520, 0x5aa62800568628005a4628005ec920, 0x5ed228005aa82800568828005a4828, 0xac4a2010b1882010a98820100569328, 0xb20c4010b1cc2010a9cc2010b44a201, 0xbd504010b5104010b4d04010ac90401, 0xa4a250109ca25010ba4e50109a4e501, 0xac906010b2506010aa506010bd22501, 0x105000000f5000000ee0b510601, 0x11d000001160000010e000000fd, 0x23e] [0xaa9a1415331644408e6a218874201456a11230b94401550511b10086d7df020511840aad994500b5586042002bb66555, 0x4d18102a554ad23178dc60725e1807d54050057d50c3005ad314015454c1400aa485020ad47d51424cf34c2a4080ad5, 0x8180404005480e04005454f0800ec9df545099]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_4 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 944204 1264416 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 1264416 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x40010000080000008002000000000080140000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x2a0000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 4, 3, 2, 6, 5], [0, 3, 5, 1, 6, 2, 4], [0, 3, 6, 1, 5, 4, 2]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3)] [43, 85, 30, 32, 99, 148, 162, 127] [29, 31, 33] (CTree.leaf 3 3 7 63 3 4 [0xee0bd622010b4e2201005ed210, 0x10e000000fe000000f5] [0x9d2478d8d12]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_5 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 944204 1264416 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 1264416 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x40010000080000008002000000000080340000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x4a0000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 4, 3, 2, 6, 5], [0, 3, 5, 1, 6, 2, 4], [0, 3, 6, 1, 5, 4, 2]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3)] [43, 85, 30, 32, 99, 148, 162, 127, 33] [29, 31, 34] (CTree.leaf 2 3 7 63 1 4 [0x116000000fe000000ee0b4e2201] [0x2709]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_6 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 944204 1264416 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 1264416 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x40010000080000008002000000000080f40000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0xa0000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 4, 3, 2, 6, 5], [0, 3, 5, 1, 6, 2, 4], [0, 3, 6, 1, 5, 4, 2]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3)] [43, 85, 30, 32, 99, 148, 162, 127, 33, 34, 35] [29, 31] (CTree.leaf 2 3 7 63 1 4 [0x11d00000115000000f5005ed210] [0x2709]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_7 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 944204 1264416 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 1264416 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x40010000080000008002000000000080740000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x8000000008a0000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 4, 3, 2, 6, 5], [0, 3, 5, 1, 6, 2, 4], [0, 3, 6, 1, 5, 4, 2]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3)] [43, 85, 30, 32, 99, 148, 162, 127, 33, 34] [29, 31, 35, 71] (CTree.leaf 6 6 63 63 28 23 [0x566618005aa91000568810005a4810, 0x566720005e652000526520005e4520, 0x526628005e462800566920005ec720, 0x5e682800526828005e4828005e6628, 0x99882010990620100569328005ed228, 0x99cc2010bc4a20109c4a2010b988201, 0xb4d040109c904010aa4a3010b9cc201, 0xb24e5010aa4e5010bd504010bd10401, 0x9a506010b5225010aca25010a4a2501, 0xee0bd506010bd1060109c90601, 0x10d000000fe00000105000000f5, 0x23e0000011e00000115] [0x20719d55038b94602bbafb2a5974a250754b6023e494e78829f2008ef8a80215928c0bd78e146102ebe85d702bbe8596, 0x34715b14031684f3402cc22630019684c3005a85c51d039b2c02965c71c02a85c514022e54a00659734802b86e5a85d4, 0x40a17443002b2d0c20028da0800861440801eb4c500220b9c200caac082001285241008b9914004735c040169b41040, 0x420e0]) (by decide) (by decide +kernel)

def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let c : Nat → Fin 24 := Fin.ofNat 24
  let a := fun x y => G.Adj (c x) (c y)
  let L := univ.filter fun v : Fin 24 => v.1 < 10
  let R := univ.filter fun v : Fin 24 => 10 ≤ v.1
  let fc := fun (v : Fin 24) S => (S.filter (G.Adj v)).card
  let eb := fun w x y : Nat => (x != y) && w.testBit (max x y * (max x y - 1) / 2 + min x y)
  let r := List.range; let g := fun k n => (r n).map (k + ·)
  let bk := [(2,8,11836064),(10,7,944204),(17,7,1264416)]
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
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x400100000800000080060008000000809c0000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x620000000 x.2 = true → ¬a x.1.1 x.1.2)) → False

def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let c : Nat → Fin 24 := Fin.ofNat 24
  let a := fun x y => G.Adj (c x) (c y)
  let L := univ.filter fun v : Fin 24 => v.1 < 10
  let R := univ.filter fun v : Fin 24 => 10 ≤ v.1
  let fc := fun (v : Fin 24) S => (S.filter (G.Adj v)).card
  let eb := fun w x y : Nat => (x != y) && w.testBit (max x y * (max x y - 1) / 2 + min x y)
  let r := List.range; let g := fun k n => (r n).map (k + ·)
  let bk := [(2,8,11836064),(10,7,944204),(17,7,1264416)]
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
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x400100000800000080020008000000809c0000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x4000000000000620000000 x.2 = true → ¬a x.1.1 x.1.2)) → False

def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let c : Nat → Fin 24 := Fin.ofNat 24
  let a := fun x y => G.Adj (c x) (c y)
  let L := univ.filter fun v : Fin 24 => v.1 < 10
  let R := univ.filter fun v : Fin 24 => 10 ≤ v.1
  let fc := fun (v : Fin 24) S => (S.filter (G.Adj v)).card
  let eb := fun w x y : Nat => (x != y) && w.testBit (max x y * (max x y - 1) / 2 + min x y)
  let r := List.range; let g := fun k n => (r n).map (k + ·)
  let bk := [(2,8,11836064),(10,7,944204),(17,7,1264416)]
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
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x40010000080000008002000800000080740000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x8a0000000 x.2 = true → ¬a x.1.1 x.1.2)) → False

def H4 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let c : Nat → Fin 24 := Fin.ofNat 24
  let a := fun x y => G.Adj (c x) (c y)
  let L := univ.filter fun v : Fin 24 => v.1 < 10
  let R := univ.filter fun v : Fin 24 => 10 ≤ v.1
  let fc := fun (v : Fin 24) S => (S.filter (G.Adj v)).card
  let eb := fun w x y : Nat => (x != y) && w.testBit (max x y * (max x y - 1) / 2 + min x y)
  let r := List.range; let g := fun k n => (r n).map (k + ·)
  let bk := [(2,8,11836064),(10,7,944204),(17,7,1264416)]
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
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x40010000000000008002000000000080140000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x80000000000000000000000020000000 x.2 = true → ¬a x.1.1 x.1.2)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 G _ hK4 hI5 c a L R fc eb r g bk fe m sc noTri outR h01 h0M h0AB hdegL hdegR h01le3 hblk hMin hCube0
  have hM : Model 944204 1264416 G := mkModel 944204 1264416 G hK4 hI5 noTri outR h01
    (fun x hx1 hx2 => by
      have hx : x = Fin.ofNat 24 (2 + (x.1 - 2)) := Fin.ext (by change x.1 = (2 + (x.1 - 2)) % 24; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      rw [hx]; exact h0M (x.1 - 2) (by omega))
    hdegL hdegR
    (by simpa [fc, filter_01_card] using h01le3)
    (fun i => by
      have hi : ⟨10 + i.1, by omega⟩ = Fin.ofNat 24 (10 + i.1) := Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
      rw [hi]; exact (h0AB i.1 i.isLt).1)
    (fun j => by
      have hj : ⟨17 + j.1, by omega⟩ = Fin.ofNat 24 (17 + j.1) := Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
      rw [hj]; exact (h0AB j.1 j.isLt).2)
    (fun i j hij => by
      have hi : ⟨2 + i.1, by omega⟩ = Fin.ofNat 24 (2 + i.1) := Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
      have hj : ⟨2 + j.1, by omega⟩ = Fin.ofNat 24 (2 + j.1) := Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
      have hb := hblk (2,8,11836064) (List.mem_cons_self) i j hij
      dsimp only [a, c, eb] at hb
      rw [bne_iff_ne.mpr (Nat.ne_of_lt hij), Bool.true_and, max_eq_right (Nat.le_of_lt hij), min_eq_left (Nat.le_of_lt hij)] at hb
      rw [hi, hj]; exact hb)
    (fun i j hij => by
      have hi : ⟨10 + i.1, by omega⟩ = Fin.ofNat 24 (10 + i.1) := Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
      have hj : ⟨10 + j.1, by omega⟩ = Fin.ofNat 24 (10 + j.1) := Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
      have hb := hblk (10,7,944204) (List.mem_cons_of_mem _ List.mem_cons_self) i j hij
      dsimp only [a, c, eb] at hb
      rw [bne_iff_ne.mpr (Nat.ne_of_lt hij), Bool.true_and, max_eq_right (Nat.le_of_lt hij), min_eq_left (Nat.le_of_lt hij)] at hb
      rw [hi, hj]; exact hb)
    (fun i j hij => by
      have hi : ⟨17 + i.1, by omega⟩ = Fin.ofNat 24 (17 + i.1) := Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
      have hj : ⟨17 + j.1, by omega⟩ = Fin.ofNat 24 (17 + j.1) := Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
      have hb := hblk (17,7,1264416) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) i j hij
      dsimp only [a, c, eb] at hb
      rw [bne_iff_ne.mpr (Nat.ne_of_lt hij), Bool.true_and, max_eq_right (Nat.le_of_lt hij), min_eq_left (Nat.le_of_lt hij)] at hb
      rw [hi, hj]; exact hb)
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 1264416 τ →
      scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym := by
    intro τ hτ
    have hle := hMin τ hτ.1 hτ.2.1 (compact_permOK hτ)
    have hle' : scoreFromPerm G 1 0 fsCanon ≤ scoreFromPerm G τ 0 fsCanon := by
      rw [scoreFromPerm_foldl_eq, scoreFromPerm_foldl_eq]; exact hle
    rw [fsCanon_eq] at hle'; exact hle'
  have hMinC : ∀ s : Equiv.Perm (Fin 24), s 0 = 0 → s 1 = 1 →
      (∀ p ∈ [(2,8,11836064),(10,7,944204),(17,7,1264416)],
        (∀ i : Fin p.2.1, p.1 ≤ (s (Fin.ofNat 24 (p.1 + i.1))).1 ∧ (s (Fin.ofNat 24 (p.1 + i.1))).1 < p.1 + p.2.1) ∧
        ∀ i j : Fin p.2.1,
          ((i.1 != j.1) && p.2.2.testBit (max i.1 j.1 * (max i.1 j.1 - 1) / 2 + min i.1 j.1)) =
          ((((s (Fin.ofNat 24 (p.1 + i.1))).1 - p.1) != ((s (Fin.ofNat 24 (p.1 + j.1))).1 - p.1)) &&
            p.2.2.testBit (max ((s (Fin.ofNat 24 (p.1 + i.1))).1 - p.1) ((s (Fin.ofNat 24 (p.1 + j.1))).1 - p.1) *
              (max ((s (Fin.ofNat 24 (p.1 + i.1))).1 - p.1) ((s (Fin.ofNat 24 (p.1 + j.1))).1 - p.1) - 1) / 2 +
              min ((s (Fin.ofNat 24 (p.1 + i.1))).1 - p.1) ((s (Fin.ofNat 24 (p.1 + j.1))).1 - p.1)))) →
      scoreFromPerm G 1 0 fsCanon ≤ scoreFromPerm G s 0 fsCanon := by
    intro s hs0 hs1 hblk
    rw [fsCanon_eq]; exact hMin' s (permOK_of_compact hs0 hs1 hblk)
  have hCube : ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x40010000000000008002000000000080140000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x20000000 x.2 = true → ¬ a x.1.1 x.1.2) := hCube0
  by_cases he_1 : G.Adj (vertex 9) (vertex 17)
  ·
    by_cases he_2 : G.Adj (vertex 2) (vertex 19)
    ·
      by_cases he_3 : G.Adj (vertex 2) (vertex 21)
      ·
        refine inl_0 hM hMin' (by
          change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x400100000800000080020000000000803c0000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x20000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))
          have hCube : ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x40010000000000008002000000000080140000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x20000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2)) := fun x hx => hCube0 x hx
          have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x400100000800000080020000000000803c0000000 y.2 = true → Nat.testBit 0x40010000000000008002000000000080140000000 y.2 = true ∨ y.2 ∈ ([127, 31, 33] : List Nat) := by decide +kernel
          have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x20000000 y.2 = true → Nat.testBit 0x20000000 y.2 = true ∨ y.2 ∈ ([] : List Nat) := by decide +kernel
          intro x hx
          refine ⟨fun ht => ?_, fun ht => ?_⟩
          · rcases htp x hx ht with h0 | hm
            · exact (hCube x hx).1 h0
            ·
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (9, 17) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 127 → y.1 = (9, 17) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_1
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (2, 19) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 31 → y.1 = (2, 19) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_2
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (2, 21) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 33 → y.1 = (2, 21) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_3
              cases hm
          · rcases htn x hx ht with h0 | hm
            · exact (hCube x hx).2 h0
            · cases hm
        )
      ·
        by_cases he_4 : G.Adj (vertex 2) (vertex 22)
        ·
          refine inl_1 hM hMin' (by
            change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x400100000800000080020000000000805c0000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x220000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))
            have hCube : ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x40010000000000008002000000000080140000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x20000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2)) := fun x hx => hCube0 x hx
            have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x400100000800000080020000000000805c0000000 y.2 = true → Nat.testBit 0x40010000000000008002000000000080140000000 y.2 = true ∨ y.2 ∈ ([127, 31, 34] : List Nat) := by decide +kernel
            have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x220000000 y.2 = true → Nat.testBit 0x20000000 y.2 = true ∨ y.2 ∈ ([33] : List Nat) := by decide +kernel
            intro x hx
            refine ⟨fun ht => ?_, fun ht => ?_⟩
            · rcases htp x hx ht with h0 | hm
              · exact (hCube x hx).1 h0
              ·
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (9, 17) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 127 → y.1 = (9, 17) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_1
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (2, 19) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 31 → y.1 = (2, 19) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_2
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (2, 22) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 34 → y.1 = (2, 22) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_4
                cases hm
            · rcases htn x hx ht with h0 | hm
              · exact (hCube x hx).2 h0
              ·
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (2, 21) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 33 → y.1 = (2, 21) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_3
                cases hm
          )
        ·
          by_cases he_5 : G.Adj (vertex 2) (vertex 23)
          ·
            by_cases he_6 : G.Adj (vertex 5) (vertex 17)
            ·
              by_cases he_7 : G.Adj (vertex 6) (vertex 18)
              ·
                refine h1 G (Model.noK4 hM) (Model.noI5 hM) (Model.noTri hM) (Model.outR hM) (Model.adj01 hM)
                  (model_not0M hM)
                  (model_0AB hM)
                  (fun v hv => Model.degL hM v (Finset.mem_filter.mp hv).2)
                  (fun u hu => Model.degR hM u (Finset.mem_filter.mp hu).2)
                  (model_common01 hM)
                  (model_of_compact hM)
                  (fun s hs0 hs1 hblk => by dsimp only; rw [← scoreFromPerm_foldl_eq, ← scoreFromPerm_foldl_eq]; exact hMinC s hs0 hs1 hblk)
                  (by
                    have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x400100000800000080060008000000809c0000000 y.2 = true → Nat.testBit 0x40010000000000008002000000000080140000000 y.2 = true ∨ y.2 ∈ ([127, 31, 35, 71, 86] : List Nat) := by decide +kernel
                    have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x620000000 y.2 = true → Nat.testBit 0x20000000 y.2 = true ∨ y.2 ∈ ([33, 34] : List Nat) := by decide +kernel
                    intro x hx
                    refine ⟨fun ht => ?_, fun ht => ?_⟩
                    · rcases htp x hx ht with h0 | hm
                      · exact (hCube x hx).1 h0
                      ·
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (9, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 127 → y.1 = (9, 17) := by decide +kernel
                            exact hdet x hx heq
                          change G.Adj (vertex x.1.1) (vertex x.1.2); rw [hxy]; exact he_1
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (2, 19) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 31 → y.1 = (2, 19) := by decide +kernel
                            exact hdet x hx heq
                          change G.Adj (vertex x.1.1) (vertex x.1.2); rw [hxy]; exact he_2
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (2, 23) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 35 → y.1 = (2, 23) := by decide +kernel
                            exact hdet x hx heq
                          change G.Adj (vertex x.1.1) (vertex x.1.2); rw [hxy]; exact he_5
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (5, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 71 → y.1 = (5, 17) := by decide +kernel
                            exact hdet x hx heq
                          change G.Adj (vertex x.1.1) (vertex x.1.2); rw [hxy]; exact he_6
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (6, 18) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 86 → y.1 = (6, 18) := by decide +kernel
                            exact hdet x hx heq
                          change G.Adj (vertex x.1.1) (vertex x.1.2); rw [hxy]; exact he_7
                        cases hm
                    · rcases htn x hx ht with h0 | hm
                      · exact (hCube x hx).2 h0
                      ·
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (2, 21) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 33 → y.1 = (2, 21) := by decide +kernel
                            exact hdet x hx heq
                          change ¬ G.Adj (vertex x.1.1) (vertex x.1.2); rw [hxy]; exact he_3
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (2, 22) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 34 → y.1 = (2, 22) := by decide +kernel
                            exact hdet x hx heq
                          change ¬ G.Adj (vertex x.1.1) (vertex x.1.2); rw [hxy]; exact he_4
                        cases hm
                  )
              ·
                refine h2 G (Model.noK4 hM) (Model.noI5 hM) (Model.noTri hM) (Model.outR hM) (Model.adj01 hM)
                  (model_not0M hM)
                  (model_0AB hM)
                  (fun v hv => Model.degL hM v (Finset.mem_filter.mp hv).2)
                  (fun u hu => Model.degR hM u (Finset.mem_filter.mp hu).2)
                  (model_common01 hM)
                  (model_of_compact hM)
                  (fun s hs0 hs1 hblk => by dsimp only; rw [← scoreFromPerm_foldl_eq, ← scoreFromPerm_foldl_eq]; exact hMinC s hs0 hs1 hblk)
                  (by
                    have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x400100000800000080020008000000809c0000000 y.2 = true → Nat.testBit 0x40010000000000008002000000000080140000000 y.2 = true ∨ y.2 ∈ ([127, 31, 35, 71] : List Nat) := by decide +kernel
                    have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x4000000000000620000000 y.2 = true → Nat.testBit 0x20000000 y.2 = true ∨ y.2 ∈ ([33, 34, 86] : List Nat) := by decide +kernel
                    intro x hx
                    refine ⟨fun ht => ?_, fun ht => ?_⟩
                    · rcases htp x hx ht with h0 | hm
                      · exact (hCube x hx).1 h0
                      ·
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (9, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 127 → y.1 = (9, 17) := by decide +kernel
                            exact hdet x hx heq
                          change G.Adj (vertex x.1.1) (vertex x.1.2); rw [hxy]; exact he_1
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (2, 19) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 31 → y.1 = (2, 19) := by decide +kernel
                            exact hdet x hx heq
                          change G.Adj (vertex x.1.1) (vertex x.1.2); rw [hxy]; exact he_2
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (2, 23) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 35 → y.1 = (2, 23) := by decide +kernel
                            exact hdet x hx heq
                          change G.Adj (vertex x.1.1) (vertex x.1.2); rw [hxy]; exact he_5
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (5, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 71 → y.1 = (5, 17) := by decide +kernel
                            exact hdet x hx heq
                          change G.Adj (vertex x.1.1) (vertex x.1.2); rw [hxy]; exact he_6
                        cases hm
                    · rcases htn x hx ht with h0 | hm
                      · exact (hCube x hx).2 h0
                      ·
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (2, 21) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 33 → y.1 = (2, 21) := by decide +kernel
                            exact hdet x hx heq
                          change ¬ G.Adj (vertex x.1.1) (vertex x.1.2); rw [hxy]; exact he_3
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (2, 22) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 34 → y.1 = (2, 22) := by decide +kernel
                            exact hdet x hx heq
                          change ¬ G.Adj (vertex x.1.1) (vertex x.1.2); rw [hxy]; exact he_4
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (6, 18) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 86 → y.1 = (6, 18) := by decide +kernel
                            exact hdet x hx heq
                          change ¬ G.Adj (vertex x.1.1) (vertex x.1.2); rw [hxy]; exact he_7
                        cases hm
                  )
            ·
              refine inl_3 hM hMin' (by
                change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x400100000800000080020000000000809c0000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x800000000620000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))
                have hCube : ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x40010000000000008002000000000080140000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x20000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2)) := fun x hx => hCube0 x hx
                have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x400100000800000080020000000000809c0000000 y.2 = true → Nat.testBit 0x40010000000000008002000000000080140000000 y.2 = true ∨ y.2 ∈ ([127, 31, 35] : List Nat) := by decide +kernel
                have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x800000000620000000 y.2 = true → Nat.testBit 0x20000000 y.2 = true ∨ y.2 ∈ ([33, 34, 71] : List Nat) := by decide +kernel
                intro x hx
                refine ⟨fun ht => ?_, fun ht => ?_⟩
                · rcases htp x hx ht with h0 | hm
                  · exact (hCube x hx).1 h0
                  ·
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (9, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 127 → y.1 = (9, 17) := by decide +kernel
                        exact hdet x hx heq
                      rw [hxy]; exact he_1
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (2, 19) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 31 → y.1 = (2, 19) := by decide +kernel
                        exact hdet x hx heq
                      rw [hxy]; exact he_2
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (2, 23) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 35 → y.1 = (2, 23) := by decide +kernel
                        exact hdet x hx heq
                      rw [hxy]; exact he_5
                    cases hm
                · rcases htn x hx ht with h0 | hm
                  · exact (hCube x hx).2 h0
                  ·
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (2, 21) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 33 → y.1 = (2, 21) := by decide +kernel
                        exact hdet x hx heq
                      rw [hxy]; exact he_3
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (2, 22) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 34 → y.1 = (2, 22) := by decide +kernel
                        exact hdet x hx heq
                      rw [hxy]; exact he_4
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (5, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 71 → y.1 = (5, 17) := by decide +kernel
                        exact hdet x hx heq
                      rw [hxy]; exact he_6
                    cases hm
              )
          ·
            refine inl_2 hM hMin' (by
              change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x400100000800000080020000000000801c0000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0xe20000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))
              have hCube : ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x40010000000000008002000000000080140000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x20000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2)) := fun x hx => hCube0 x hx
              have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x400100000800000080020000000000801c0000000 y.2 = true → Nat.testBit 0x40010000000000008002000000000080140000000 y.2 = true ∨ y.2 ∈ ([127, 31] : List Nat) := by decide +kernel
              have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0xe20000000 y.2 = true → Nat.testBit 0x20000000 y.2 = true ∨ y.2 ∈ ([33, 34, 35] : List Nat) := by decide +kernel
              intro x hx
              refine ⟨fun ht => ?_, fun ht => ?_⟩
              · rcases htp x hx ht with h0 | hm
                · exact (hCube x hx).1 h0
                ·
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (9, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 127 → y.1 = (9, 17) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_1
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (2, 19) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 31 → y.1 = (2, 19) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_2
                  cases hm
              · rcases htn x hx ht with h0 | hm
                · exact (hCube x hx).2 h0
                ·
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (2, 21) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 33 → y.1 = (2, 21) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_3
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (2, 22) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 34 → y.1 = (2, 22) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_4
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (2, 23) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 35 → y.1 = (2, 23) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_5
                  cases hm
            )
    ·
      by_cases he_8 : G.Adj (vertex 2) (vertex 21)
      ·
        by_cases he_9 : G.Adj (vertex 2) (vertex 22)
        ·
          by_cases he_10 : G.Adj (vertex 2) (vertex 23)
          ·
            refine inl_6 hM hMin' (by
              change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x40010000080000008002000000000080f40000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0xa0000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))
              have hCube : ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x40010000000000008002000000000080140000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x20000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2)) := fun x hx => hCube0 x hx
              have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x40010000080000008002000000000080f40000000 y.2 = true → Nat.testBit 0x40010000000000008002000000000080140000000 y.2 = true ∨ y.2 ∈ ([127, 33, 34, 35] : List Nat) := by decide +kernel
              have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0xa0000000 y.2 = true → Nat.testBit 0x20000000 y.2 = true ∨ y.2 ∈ ([31] : List Nat) := by decide +kernel
              intro x hx
              refine ⟨fun ht => ?_, fun ht => ?_⟩
              · rcases htp x hx ht with h0 | hm
                · exact (hCube x hx).1 h0
                ·
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (9, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 127 → y.1 = (9, 17) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_1
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (2, 21) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 33 → y.1 = (2, 21) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_8
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (2, 22) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 34 → y.1 = (2, 22) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_9
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (2, 23) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 35 → y.1 = (2, 23) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_10
                  cases hm
              · rcases htn x hx ht with h0 | hm
                · exact (hCube x hx).2 h0
                ·
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (2, 19) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 31 → y.1 = (2, 19) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_2
                  cases hm
            )
          ·
            by_cases he_11 : G.Adj (vertex 5) (vertex 17)
            ·
              refine h3 G (Model.noK4 hM) (Model.noI5 hM) (Model.noTri hM) (Model.outR hM) (Model.adj01 hM)
                (model_not0M hM)
                (model_0AB hM)
                (fun v hv => Model.degL hM v (Finset.mem_filter.mp hv).2)
                (fun u hu => Model.degR hM u (Finset.mem_filter.mp hu).2)
                (model_common01 hM)
                (model_of_compact hM)
                (fun s hs0 hs1 hblk => by dsimp only; rw [← scoreFromPerm_foldl_eq, ← scoreFromPerm_foldl_eq]; exact hMinC s hs0 hs1 hblk)
                (by
                  have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x40010000080000008002000800000080740000000 y.2 = true → Nat.testBit 0x40010000000000008002000000000080140000000 y.2 = true ∨ y.2 ∈ ([127, 33, 34, 71] : List Nat) := by decide +kernel
                  have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x8a0000000 y.2 = true → Nat.testBit 0x20000000 y.2 = true ∨ y.2 ∈ ([31, 35] : List Nat) := by decide +kernel
                  intro x hx
                  refine ⟨fun ht => ?_, fun ht => ?_⟩
                  · rcases htp x hx ht with h0 | hm
                    · exact (hCube x hx).1 h0
                    ·
                      rcases List.mem_cons.mp hm with heq | hm
                      · have hxy : x.1 = (9, 17) := by
                          have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 127 → y.1 = (9, 17) := by decide +kernel
                          exact hdet x hx heq
                        change G.Adj (vertex x.1.1) (vertex x.1.2); rw [hxy]; exact he_1
                      rcases List.mem_cons.mp hm with heq | hm
                      · have hxy : x.1 = (2, 21) := by
                          have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 33 → y.1 = (2, 21) := by decide +kernel
                          exact hdet x hx heq
                        change G.Adj (vertex x.1.1) (vertex x.1.2); rw [hxy]; exact he_8
                      rcases List.mem_cons.mp hm with heq | hm
                      · have hxy : x.1 = (2, 22) := by
                          have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 34 → y.1 = (2, 22) := by decide +kernel
                          exact hdet x hx heq
                        change G.Adj (vertex x.1.1) (vertex x.1.2); rw [hxy]; exact he_9
                      rcases List.mem_cons.mp hm with heq | hm
                      · have hxy : x.1 = (5, 17) := by
                          have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 71 → y.1 = (5, 17) := by decide +kernel
                          exact hdet x hx heq
                        change G.Adj (vertex x.1.1) (vertex x.1.2); rw [hxy]; exact he_11
                      cases hm
                  · rcases htn x hx ht with h0 | hm
                    · exact (hCube x hx).2 h0
                    ·
                      rcases List.mem_cons.mp hm with heq | hm
                      · have hxy : x.1 = (2, 19) := by
                          have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 31 → y.1 = (2, 19) := by decide +kernel
                          exact hdet x hx heq
                        change ¬ G.Adj (vertex x.1.1) (vertex x.1.2); rw [hxy]; exact he_2
                      rcases List.mem_cons.mp hm with heq | hm
                      · have hxy : x.1 = (2, 23) := by
                          have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 35 → y.1 = (2, 23) := by decide +kernel
                          exact hdet x hx heq
                        change ¬ G.Adj (vertex x.1.1) (vertex x.1.2); rw [hxy]; exact he_10
                      cases hm
                )
            ·
              refine inl_7 hM hMin' (by
                change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x40010000080000008002000000000080740000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x8000000008a0000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))
                have hCube : ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x40010000000000008002000000000080140000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x20000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2)) := fun x hx => hCube0 x hx
                have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x40010000080000008002000000000080740000000 y.2 = true → Nat.testBit 0x40010000000000008002000000000080140000000 y.2 = true ∨ y.2 ∈ ([127, 33, 34] : List Nat) := by decide +kernel
                have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x8000000008a0000000 y.2 = true → Nat.testBit 0x20000000 y.2 = true ∨ y.2 ∈ ([31, 35, 71] : List Nat) := by decide +kernel
                intro x hx
                refine ⟨fun ht => ?_, fun ht => ?_⟩
                · rcases htp x hx ht with h0 | hm
                  · exact (hCube x hx).1 h0
                  ·
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (9, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 127 → y.1 = (9, 17) := by decide +kernel
                        exact hdet x hx heq
                      rw [hxy]; exact he_1
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (2, 21) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 33 → y.1 = (2, 21) := by decide +kernel
                        exact hdet x hx heq
                      rw [hxy]; exact he_8
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (2, 22) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 34 → y.1 = (2, 22) := by decide +kernel
                        exact hdet x hx heq
                      rw [hxy]; exact he_9
                    cases hm
                · rcases htn x hx ht with h0 | hm
                  · exact (hCube x hx).2 h0
                  ·
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (2, 19) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 31 → y.1 = (2, 19) := by decide +kernel
                        exact hdet x hx heq
                      rw [hxy]; exact he_2
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (2, 23) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 35 → y.1 = (2, 23) := by decide +kernel
                        exact hdet x hx heq
                      rw [hxy]; exact he_10
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (5, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 71 → y.1 = (5, 17) := by decide +kernel
                        exact hdet x hx heq
                      rw [hxy]; exact he_11
                    cases hm
              )
        ·
          refine inl_5 hM hMin' (by
            change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x40010000080000008002000000000080340000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x4a0000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))
            have hCube : ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x40010000000000008002000000000080140000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x20000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2)) := fun x hx => hCube0 x hx
            have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x40010000080000008002000000000080340000000 y.2 = true → Nat.testBit 0x40010000000000008002000000000080140000000 y.2 = true ∨ y.2 ∈ ([127, 33] : List Nat) := by decide +kernel
            have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x4a0000000 y.2 = true → Nat.testBit 0x20000000 y.2 = true ∨ y.2 ∈ ([31, 34] : List Nat) := by decide +kernel
            intro x hx
            refine ⟨fun ht => ?_, fun ht => ?_⟩
            · rcases htp x hx ht with h0 | hm
              · exact (hCube x hx).1 h0
              ·
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (9, 17) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 127 → y.1 = (9, 17) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_1
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (2, 21) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 33 → y.1 = (2, 21) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_8
                cases hm
            · rcases htn x hx ht with h0 | hm
              · exact (hCube x hx).2 h0
              ·
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (2, 19) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 31 → y.1 = (2, 19) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_2
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (2, 22) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 34 → y.1 = (2, 22) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_9
                cases hm
          )
      ·
        refine inl_4 hM hMin' (by
          change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x40010000080000008002000000000080140000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x2a0000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))
          have hCube : ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x40010000000000008002000000000080140000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x20000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2)) := fun x hx => hCube0 x hx
          have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x40010000080000008002000000000080140000000 y.2 = true → Nat.testBit 0x40010000000000008002000000000080140000000 y.2 = true ∨ y.2 ∈ ([127] : List Nat) := by decide +kernel
          have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x2a0000000 y.2 = true → Nat.testBit 0x20000000 y.2 = true ∨ y.2 ∈ ([31, 33] : List Nat) := by decide +kernel
          intro x hx
          refine ⟨fun ht => ?_, fun ht => ?_⟩
          · rcases htp x hx ht with h0 | hm
            · exact (hCube x hx).1 h0
            ·
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (9, 17) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 127 → y.1 = (9, 17) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_1
              cases hm
          · rcases htn x hx ht with h0 | hm
            · exact (hCube x hx).2 h0
            ·
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (2, 19) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 31 → y.1 = (2, 19) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_2
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (2, 21) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 33 → y.1 = (2, 21) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_8
              cases hm
        )
  ·
    refine h4 G (Model.noK4 hM) (Model.noI5 hM) (Model.noTri hM) (Model.outR hM) (Model.adj01 hM)
      (model_not0M hM)
      (model_0AB hM)
      (fun v hv => Model.degL hM v (Finset.mem_filter.mp hv).2)
      (fun u hu => Model.degR hM u (Finset.mem_filter.mp hu).2)
      (model_common01 hM)
      (model_of_compact hM)
      (fun s hs0 hs1 hblk => by dsimp only; rw [← scoreFromPerm_foldl_eq, ← scoreFromPerm_foldl_eq]; exact hMinC s hs0 hs1 hblk)
      (by
        have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x40010000000000008002000000000080140000000 y.2 = true → Nat.testBit 0x40010000000000008002000000000080140000000 y.2 = true ∨ y.2 ∈ ([] : List Nat) := by decide +kernel
        have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x80000000000000000000000020000000 y.2 = true → Nat.testBit 0x20000000 y.2 = true ∨ y.2 ∈ ([127] : List Nat) := by decide +kernel
        intro x hx
        refine ⟨fun ht => ?_, fun ht => ?_⟩
        · rcases htp x hx ht with h0 | hm
          · exact (hCube x hx).1 h0
          · cases hm
        · rcases htn x hx ht with h0 | hm
          · exact (hCube x hx).2 h0
          ·
            rcases List.mem_cons.mp hm with heq | hm
            · have hxy : x.1 = (9, 17) := by
                have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 127 → y.1 = (9, 17) := by decide +kernel
                exact hdet x hx heq
              change ¬ G.Adj (vertex x.1.1) (vertex x.1.2); rw [hxy]; exact he_1
            cases hm
      )

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
