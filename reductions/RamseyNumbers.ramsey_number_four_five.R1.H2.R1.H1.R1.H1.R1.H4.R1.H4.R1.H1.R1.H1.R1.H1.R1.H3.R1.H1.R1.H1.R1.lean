import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1

open Finset SimpleGraph
open private Model Model.noK4 Model.noI5 Model.noTri Model.outR Model.adj01 Model.degL Model.degR mkModel feCanon feCanon_eq fsCanon fsCanon_eq ofNat_eq_vertex model_of_compact permOK_of_compact compact_permOK scoreFromPerm_foldl_eq filter_01_card model_not0M model_0AB model_common01 exists_lexmin_orbit Model_comap PermOK scoreFromPerm freeEdgesSym freeEdgeList vertex refuteCubeTree_sound CTree from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_0 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 946323 1755936 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 946323 1755936 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x0 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x100000000000000000000000000000000000000000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 6, 5], [0, 1, 2, 4, 3, 5, 6], [0, 1, 2, 4, 3, 6, 5], [0, 2, 1, 5, 6, 3, 4], [0, 2, 1, 5, 6, 4, 3], [0, 2, 1, 6, 5, 3, 4], [0, 2, 1, 6, 5, 4, 3]] [[0, 1, 2, 3, 4, 5, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)] [] [176] (CTree.leaf 4 4 15 63 9 4 [0xaa4000007740003b28a00078063, 0xae400000ad400000ac400000aac, 0x58600000aec] [0x12a91043282043a110237402456202455024403a220a33]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_1 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 946323 1755936 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 946323 1755936 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x100000000000000000000000000000000080000000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x2000000000000000000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 6, 5], [0, 1, 2, 4, 3, 5, 6], [0, 1, 2, 4, 3, 6, 5], [0, 2, 1, 5, 6, 3, 4], [0, 2, 1, 5, 6, 4, 3], [0, 2, 1, 6, 5, 3, 4], [0, 2, 1, 6, 5, 4, 3]] [[0, 1, 2, 3, 4, 5, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)] [176, 43] [85] (CTree.leaf 2 2 3 63 1 3 [0x2ae0000015d00000004] [0xe5]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_2 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 946323 1755936 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 946323 1755936 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x100000000000000000000002000000000080020000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x0 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 6, 5], [0, 1, 2, 4, 3, 5, 6], [0, 1, 2, 4, 3, 6, 5], [0, 2, 1, 5, 6, 3, 4], [0, 2, 1, 5, 6, 4, 3], [0, 2, 1, 6, 5, 3, 4], [0, 2, 1, 6, 5, 4, 3]] [[0, 1, 2, 3, 4, 5, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)] [176, 43, 85, 29] [] (CTree.leaf 8 8 255 63 55 33 [0x5aa810005e681000566810005e2810, 0x5e2718005e2618005e2910005ec810, 0x5ec718005aa718005e671800566718, 0x566520005a4520005ed518005eb318, 0x566720005a4720005ec520005e6520, 0x5e6920005e2920005ec720005e6720, 0x5e2628005ed520005eb320005ec920, 0x5aa628005e662800566628005a4628, 0x5e6828005a4828005e2828005ec628, 0x5eb32800569328005ec828005aa828, 0x5e2838005ed530005eb330005ed528, 0x569338005ec838005e6838005a4838, 0x5ed540005eb340005ed538005eb338, 0xa90620109906201005ed548005eb348, 0xa988201099882010b9462010b906201, 0xb1ca201099ca2010b9882010b188201, 0xaa0830109a083010b9cc2010b9ca201, 0xaa4a30109a4a3010ba083010b208301, 0xba503010b2503010ba4a3010b24a301, 0xaa0c40109a0c4010920c4010b4d2301, 0xac5040109c504010ba0c4010b20c401, 0xb4e24010aca240109ca24010b450401, 0xba4e5010b24e5010aa4e50109a4e501, 0xb4ce5010b44e5010ac4e50109c4e501, 0xaca25010a4a250109ca25010b4d2501, 0xaa4e60109a4e6010b5225010b4e2501, 0xba506010b2506010ba4e6010b24e601, 0xb4e270109ca27010b4d27010b4d2601, 0xb4e280109ca28010b4d28010b522701, 0x1340000011c0000001c0000000c, 0x17c0000016c0000015400000144, 0x56c0000055c000005540000018c, 0xed000002ad0000015d] [0x6400837e813e0639173518585684413a0816765b0f6263006263642762003912495b16756528485a0b84008241421c75008182753e0082813e39073900837e7e, 0x2b1f503c3b023b00837e846b4b063918643a1159611521426400837e063917198458188400837e061719455158643a1159154275216584008281074208150c70, 0x17844b6b645802350e3a125b1642752b6568280b4802008281070e4248080c5b70712030680e00391b6b4b723b413a0c0e6e38440a02370200391b125b611642, 0x60d3a626339170b16581511590b00837e82816263020639170742080b160c3258494d5e1a0d25440d00837e63020639175b696e1d23154e580f0b00837e0639, 0x1763027675083a0458151159020016125b0400837e6306390d3a0b42021261111f4f6d3b0200837e060b420d3a63023917581a1161216d3d2a503c040200837e, 0x19581804413a1508596770325a681e0200837e04063917021958183611475965295a48090400837e3e8106391702195818767508153a59110400837e3e810639, 0x4828102074c06795812651f244f09008281024a5c07086c0670150a2e4306008281024a076c5c160c2f4506008381047804008381770400837e810639170236, 0x797a7b7c06096a0a0b705d1611580600026c6a7d2c0b0004827e810206797a7b7c155816125f7d082c4c0a0004818202066279074c091a1157650f2621510900, 0x5d652e747323090004827e8306395201797a7b7c0b6209312e5e7473272366090004827e8306395201797a7b7c0b706f2f3274555e3313545610090004827e02, 0x818202830639797a7b7c0907464a017d0a285e313270090002818304827e797a7b7c0639090746017d4a5d6531295e0a0004827e830639797a7b7c62520b0109, 0x7e7b627c0639095c6a0746017d0a5d65212926515e0f565714010002818304827e797a7b7c0639096a0746017d5c1f28244f5e74733426545f142d6f0a00047e, 0x10204072e74532f2615403905060007020122010006024a020006024c0700048106080600013e7606000201825c6a1c04000479010100047a01010083828102, 0x10203800100837e7f030001040207032474532f26114039050200010702063f086026745503123903000107042f74550316390800]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_3 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 946323 1755936 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 946323 1755936 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x100000000000000000000002000000000080000000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x60000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 6, 5], [0, 1, 2, 4, 3, 5, 6], [0, 1, 2, 4, 3, 6, 5], [0, 2, 1, 5, 6, 3, 4], [0, 2, 1, 5, 6, 4, 3], [0, 2, 1, 6, 5, 3, 4], [0, 2, 1, 6, 5, 4, 3]] [[0, 1, 2, 3, 4, 5, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)] [176, 43, 85] [29, 30] (CTree.leaf 3 3 7 63 4 4 [0xaca22010a4a220109ca220100569310, 0xf6000000ee] [0x4e1235906ad8d52]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_4 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 946323 1755936 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 946323 1755936 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x100000000000000000000002000000000080040000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x8000000000000000020000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 6, 5], [0, 1, 2, 4, 3, 5, 6], [0, 1, 2, 4, 3, 6, 5], [0, 2, 1, 5, 6, 3, 4], [0, 2, 1, 5, 6, 4, 3], [0, 2, 1, 6, 5, 3, 4], [0, 2, 1, 6, 5, 4, 3]] [[0, 1, 2, 3, 4, 5, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7)] [176, 43, 85, 30] [29, 99] (CTree.leaf 3 3 7 63 3 4 [0x15d0000001c0000000c089ca201, 0x31e000000ee000002ad] [0x1ca644a90dc9]) (by decide) (by decide +kernel)

def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let c : Nat → Fin 24 := Fin.ofNat 24
  let a := fun x y => G.Adj (c x) (c y)
  let L := univ.filter fun v : Fin 24 => v.1 < 10
  let R := univ.filter fun v : Fin 24 => 10 ≤ v.1
  let fc := fun (v : Fin 24) S => (S.filter (G.Adj v)).card
  let eb := fun w x y : Nat => (x != y) && w.testBit (max x y * (max x y - 1) / 2 + min x y)
  let r := List.range; let g := fun k n => (r n).map (k + ·)
  let bk := [(2,8,11836064),(10,7,946323),(17,7,1755936)]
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
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x100040000000080000008002000000000080040000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x20000000 x.2 = true → ¬a x.1.1 x.1.2)) → False

def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let c : Nat → Fin 24 := Fin.ofNat 24
  let a := fun x y => G.Adj (c x) (c y)
  let L := univ.filter fun v : Fin 24 => v.1 < 10
  let R := univ.filter fun v : Fin 24 => 10 ≤ v.1
  let fc := fun (v : Fin 24) S => (S.filter (G.Adj v)).card
  let eb := fun w x y : Nat => (x != y) && w.testBit (max x y * (max x y - 1) / 2 + min x y)
  let r := List.range; let g := fun k n => (r n).map (k + ·)
  let bk := [(2,8,11836064),(10,7,946323),(17,7,1755936)]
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
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x100000000000080000008002000000000080040000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x40000000000000000000000000000000020000000 x.2 = true → ¬a x.1.1 x.1.2)) → False

def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let c : Nat → Fin 24 := Fin.ofNat 24
  let a := fun x y => G.Adj (c x) (c y)
  let L := univ.filter fun v : Fin 24 => v.1 < 10
  let R := univ.filter fun v : Fin 24 => 10 ≤ v.1
  let fc := fun (v : Fin 24) S => (S.filter (G.Adj v)).card
  let eb := fun w x y : Nat => (x != y) && w.testBit (max x y * (max x y - 1) / 2 + min x y)
  let r := List.range; let g := fun k n => (r n).map (k + ·)
  let bk := [(2,8,11836064),(10,7,946323),(17,7,1755936)]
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
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x100000000000000000008002000000000080040000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x80000000000000000000000020000000 x.2 = true → ¬a x.1.1 x.1.2)) → False

def H4 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let c : Nat → Fin 24 := Fin.ofNat 24
  let a := fun x y => G.Adj (c x) (c y)
  let L := univ.filter fun v : Fin 24 => v.1 < 10
  let R := univ.filter fun v : Fin 24 => 10 ≤ v.1
  let fc := fun (v : Fin 24) S => (S.filter (G.Adj v)).card
  let eb := fun w x y : Nat => (x != y) && w.testBit (max x y * (max x y - 1) / 2 + min x y)
  let r := List.range; let g := fun k n => (r n).map (k + ·)
  let bk := [(2,8,11836064),(10,7,946323),(17,7,1755936)]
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
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x100000000000000000000000000000000000000000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x80000000000 x.2 = true → ¬a x.1.1 x.1.2)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  classical
  intro h1 h2 h3 h4 w hw G _ hK4 hI5 L R noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj
  simp only [List.mem_singleton] at hw; subst hw
  have hM : Model 946323 1755936 G := mkModel 946323 1755936 G hK4 hI5 noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj
  obtain ⟨σ0, hσ0_ok, hσ0_min⟩ := exists_lexmin_orbit hM
  let G' := G.comap σ0
  have hM' : Model 946323 1755936 G' := Model_comap hM hσ0_ok
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PermOK 946323 1755936 τ →
      scoreFromPerm G' 1 0 freeEdgesSym ≤ scoreFromPerm G' τ 0 freeEdgesSym := by
    intro τ hτ
    have h1 := hσ0_min τ hτ
    have hg1 : ∀ (xs : List (Nat × Nat)) (acc : Nat), scoreFromPerm G' 1 acc xs = scoreFromPerm G σ0 acc xs := by
      intro xs; induction xs with | nil => intro _; rfl | cons _ _ ih => intro _; simp only [scoreFromPerm]; exact ih _
    have hg2 : ∀ (xs : List (Nat × Nat)) (acc : Nat), scoreFromPerm G' τ acc xs = scoreFromPerm G (σ0 * τ) acc xs := by
      intro xs; induction xs with | nil => intro _; rfl | cons _ _ ih => intro _; simp only [scoreFromPerm]; exact ih _
    rw [hg1 freeEdgesSym 0, hg2 freeEdgesSym 0]; exact h1
  have hMinC : ∀ s : Equiv.Perm (Fin 24), s 0 = 0 → s 1 = 1 →
      (∀ p ∈ [(2,8,11836064),(10,7,946323),(17,7,1755936)],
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
  by_cases he_1 : G'.Adj (vertex 16) (vertex 17)
  ·
    by_cases he_2 : G'.Adj (vertex 3) (vertex 17)
    ·
      by_cases he_3 : G'.Adj (vertex 6) (vertex 17)
      ·
        by_cases he_4 : G'.Adj (vertex 2) (vertex 17)
        ·
          refine inl_2 hM' hMin' (by
            change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x100000000000000000000002000000000080020000000 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x0 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
            have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x100000000000000000000002000000000080020000000 y.2 = true → y.2 ∈ ([176, 43, 85, 29] : List Nat) := by decide +kernel
            have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x0 y.2 = true → y.2 ∈ ([] : List Nat) := by decide +kernel
            intro x hx
            refine ⟨fun ht => ?_, fun ht => ?_⟩
            · have hm := htp x hx ht
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (16, 17) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 176 → y.1 = (16, 17) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_1
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (3, 17) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_2
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (6, 17) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_3
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (2, 17) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_4
              cases hm
            · cases (htn x hx ht)
          )
        ·
          by_cases he_5 : G'.Adj (vertex 2) (vertex 18)
          ·
            by_cases he_6 : G'.Adj (vertex 7) (vertex 17)
            ·
              by_cases he_7 : G'.Adj (vertex 9) (vertex 17)
              ·
                by_cases he_8 : G'.Adj (vertex 14) (vertex 17)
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
                      have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x100040000000080000008002000000000080040000000 y.2 = true → y.2 ∈ ([176, 43, 85, 30, 99, 127, 162] : List Nat) := by decide +kernel
                      have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x20000000 y.2 = true → y.2 ∈ ([29] : List Nat) := by decide +kernel
                      intro x hx
                      refine ⟨fun ht => ?_, fun ht => ?_⟩
                      · have hm := htp x hx ht
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (16, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 176 → y.1 = (16, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_1
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (3, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_2
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (6, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_3
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (2, 18) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 30 → y.1 = (2, 18) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_5
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (7, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 99 → y.1 = (7, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_6
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (9, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 127 → y.1 = (9, 17) := by decide +kernel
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
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_4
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
                      have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x100000000000080000008002000000000080040000000 y.2 = true → y.2 ∈ ([176, 43, 85, 30, 99, 127] : List Nat) := by decide +kernel
                      have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x40000000000000000000000000000000020000000 y.2 = true → y.2 ∈ ([29, 162] : List Nat) := by decide +kernel
                      intro x hx
                      refine ⟨fun ht => ?_, fun ht => ?_⟩
                      · have hm := htp x hx ht
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (16, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 176 → y.1 = (16, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_1
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (3, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_2
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (6, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_3
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (2, 18) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 30 → y.1 = (2, 18) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_5
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (7, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 99 → y.1 = (7, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_6
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (9, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 127 → y.1 = (9, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_7
                        cases hm
                      · have hm := htn x hx ht
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (2, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_4
                        rcases List.mem_cons.mp hm with heq | hm
                        · have hxy : x.1 = (14, 17) := by
                            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 162 → y.1 = (14, 17) := by decide +kernel
                            exact hdet x hx heq
                          dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_8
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
                    have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x100000000000000000008002000000000080040000000 y.2 = true → y.2 ∈ ([176, 43, 85, 30, 99] : List Nat) := by decide +kernel
                    have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x80000000000000000000000020000000 y.2 = true → y.2 ∈ ([29, 127] : List Nat) := by decide +kernel
                    intro x hx
                    refine ⟨fun ht => ?_, fun ht => ?_⟩
                    · have hm := htp x hx ht
                      rcases List.mem_cons.mp hm with heq | hm
                      · have hxy : x.1 = (16, 17) := by
                          have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 176 → y.1 = (16, 17) := by decide +kernel
                          exact hdet x hx heq
                        dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_1
                      rcases List.mem_cons.mp hm with heq | hm
                      · have hxy : x.1 = (3, 17) := by
                          have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                          exact hdet x hx heq
                        dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_2
                      rcases List.mem_cons.mp hm with heq | hm
                      · have hxy : x.1 = (6, 17) := by
                          have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
                          exact hdet x hx heq
                        dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_3
                      rcases List.mem_cons.mp hm with heq | hm
                      · have hxy : x.1 = (2, 18) := by
                          have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 30 → y.1 = (2, 18) := by decide +kernel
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
                      · have hxy : x.1 = (2, 17) := by
                          have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                          exact hdet x hx heq
                        dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_4
                      rcases List.mem_cons.mp hm with heq | hm
                      · have hxy : x.1 = (9, 17) := by
                          have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 127 → y.1 = (9, 17) := by decide +kernel
                          exact hdet x hx heq
                        dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_7
                      cases hm
                  )
            ·
              refine inl_4 hM' hMin' (by
                change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x100000000000000000000002000000000080040000000 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x8000000000000000020000000 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
                have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x100000000000000000000002000000000080040000000 y.2 = true → y.2 ∈ ([176, 43, 85, 30] : List Nat) := by decide +kernel
                have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x8000000000000000020000000 y.2 = true → y.2 ∈ ([29, 99] : List Nat) := by decide +kernel
                intro x hx
                refine ⟨fun ht => ?_, fun ht => ?_⟩
                · have hm := htp x hx ht
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (16, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 176 → y.1 = (16, 17) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_1
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (3, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_2
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (6, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_3
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (2, 18) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 30 → y.1 = (2, 18) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_5
                  cases hm
                · have hm := htn x hx ht
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (2, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_4
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (7, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 99 → y.1 = (7, 17) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_6
                  cases hm
              )
          ·
            refine inl_3 hM' hMin' (by
              change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x100000000000000000000002000000000080000000000 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x60000000 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
              have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x100000000000000000000002000000000080000000000 y.2 = true → y.2 ∈ ([176, 43, 85] : List Nat) := by decide +kernel
              have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x60000000 y.2 = true → y.2 ∈ ([29, 30] : List Nat) := by decide +kernel
              intro x hx
              refine ⟨fun ht => ?_, fun ht => ?_⟩
              · have hm := htp x hx ht
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (16, 17) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 176 → y.1 = (16, 17) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_1
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (3, 17) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_2
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (6, 17) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_3
                cases hm
              · have hm := htn x hx ht
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (2, 17) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_4
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (2, 18) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 30 → y.1 = (2, 18) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_5
                cases hm
            )
      ·
        refine inl_1 hM' hMin' (by
          change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x100000000000000000000000000000000080000000000 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x2000000000000000000000 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
          have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x100000000000000000000000000000000080000000000 y.2 = true → y.2 ∈ ([176, 43] : List Nat) := by decide +kernel
          have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x2000000000000000000000 y.2 = true → y.2 ∈ ([85] : List Nat) := by decide +kernel
          intro x hx
          refine ⟨fun ht => ?_, fun ht => ?_⟩
          · have hm := htp x hx ht
            rcases List.mem_cons.mp hm with heq | hm
            · have hxy : x.1 = (16, 17) := by
                have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 176 → y.1 = (16, 17) := by decide +kernel
                exact hdet x hx heq
              rw [hxy]; exact he_1
            rcases List.mem_cons.mp hm with heq | hm
            · have hxy : x.1 = (3, 17) := by
                have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                exact hdet x hx heq
              rw [hxy]; exact he_2
            cases hm
          · have hm := htn x hx ht
            rcases List.mem_cons.mp hm with heq | hm
            · have hxy : x.1 = (6, 17) := by
                have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
                exact hdet x hx heq
              rw [hxy]; exact he_3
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
          have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x100000000000000000000000000000000000000000000 y.2 = true → y.2 ∈ ([176] : List Nat) := by decide +kernel
          have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x80000000000 y.2 = true → y.2 ∈ ([43] : List Nat) := by decide +kernel
          intro x hx
          refine ⟨fun ht => ?_, fun ht => ?_⟩
          · have hm := htp x hx ht
            rcases List.mem_cons.mp hm with heq | hm
            · have hxy : x.1 = (16, 17) := by
                have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 176 → y.1 = (16, 17) := by decide +kernel
                exact hdet x hx heq
              dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_1
            cases hm
          · have hm := htn x hx ht
            rcases List.mem_cons.mp hm with heq | hm
            · have hxy : x.1 = (3, 17) := by
                have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                exact hdet x hx heq
              dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_2
            cases hm
        )
  ·
    refine inl_0 hM' hMin' (by
      change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x0 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x100000000000000000000000000000000000000000000 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
      have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x0 y.2 = true → y.2 ∈ ([] : List Nat) := by decide +kernel
      have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x100000000000000000000000000000000000000000000 y.2 = true → y.2 ∈ ([176] : List Nat) := by decide +kernel
      intro x hx
      refine ⟨fun ht => ?_, fun ht => ?_⟩
      · cases (htp x hx ht)
      · have hm := htn x hx ht
        rcases List.mem_cons.mp hm with heq | hm
        · have hxy : x.1 = (16, 17) := by
            have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 176 → y.1 = (16, 17) := by decide +kernel
            exact hdet x hx heq
          rw [hxy]; exact he_1
        cases hm
    )

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
