import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1

open Finset SimpleGraph
open private Model Model.noK4 Model.noI5 Model.noTri Model.outR Model.adj01 Model.degL Model.degR mkModel feCanon feCanon_eq fsCanon fsCanon_eq ofNat_eq_vertex model_of_compact permOK_of_compact compact_permOK scoreFromPerm_foldl_eq filter_01_card model_not0M model_0AB model_common01 exists_lexmin_orbit Model_comap PermOK scoreFromPerm freeEdgesSym freeEdgeList vertex refuteCubeTree_sound CTree from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_0 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 944204 432800 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 432800 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x20000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x80000000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 3, 2, 5, 4, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (2,1)] [29] [43] (CTree.leaf 2 2 3 63 1 3 [0xed0000015e00000224] [0xb5]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_1 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 944204 432800 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 432800 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x0 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x200080020000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 3, 2, 5, 4, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (2,1)] [] [43, 29, 57] (CTree.leaf 2 3 7 63 1 4 [0x1ce000000ee0000015e08906201] [0x3509]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_2 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 944204 432800 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 432800 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x200000000000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x800000080020000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 3, 2, 5, 4, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (2,1)] [57] [43, 29, 71] (CTree.leaf 2 3 7 63 1 4 [0x23e000000ee0000015e08946201] [0x3509]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_3 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 944204 432800 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 432800 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x800200000000000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x80000000000000000000080020000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 3, 2, 5, 4, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (2,1)] [57, 71] [43, 29, 127] (CTree.leaf 6 6 63 63 36 8 [0x5a4618005e9310005a6910005a4910, 0xb906201005e2720005e2520005e6618, 0xb9882010b446201094462010b946201, 0x9ca22010b44c2010b9cc201089cc201, 0xb45230109c5230108a503010a4a2201, 0x24000000140b45260109c52601, 0x124000000640000005400000044, 0x174000001640000014c0000013c, 0x1cc000001ac0000019400000184, 0x58c0000057400000564000001d4, 0xee0000015e000005b4000005ac, 0x3fe0000023d000001cd] [0x28a01cbdd91c00d49c8dc00d49c89c01dbdc85c02bbd248076c34d02f720740b6e71f700b6e71e700b2b71d700b2b71c, 0xa4ad9ca02fb26280addb1728b3c4100addbd72945845002976d7017b8d697017add65700db9761701dad75c072cae5, 0x4006fad304006f7550800541020400c71c0b4d38c1c700a0430c006c401001b11280504281a8100ab2fa4a00a4ada0a, 0x206eb460400432410010c80801c2045]) (by decide) (by decide +kernel)

def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let c : Nat → Fin 24 := Fin.ofNat 24
  let a := fun x y => G.Adj (c x) (c y)
  let L := univ.filter fun v : Fin 24 => v.1 < 10
  let R := univ.filter fun v : Fin 24 => 10 ≤ v.1
  let fc := fun (v : Fin 24) S => (S.filter (G.Adj v)).card
  let eb := fun w x y : Nat => (x != y) && w.testBit (max x y * (max x y - 1) / 2 + min x y)
  let r := List.range; let g := fun k n => (r n).map (k + ·)
  let bk := [(2,8,11836064),(10,7,944204),(17,7,432800)]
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
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x80000000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x0 x.2 = true → ¬a x.1.1 x.1.2)) → False

def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let c : Nat → Fin 24 := Fin.ofNat 24
  let a := fun x y => G.Adj (c x) (c y)
  let L := univ.filter fun v : Fin 24 => v.1 < 10
  let R := univ.filter fun v : Fin 24 => 10 ≤ v.1
  let fc := fun (v : Fin 24) S => (S.filter (G.Adj v)).card
  let eb := fun w x y : Nat => (x != y) && w.testBit (max x y * (max x y - 1) / 2 + min x y)
  let r := List.range; let g := fun k n => (r n).map (k + ·)
  let bk := [(2,8,11836064),(10,7,944204),(17,7,432800)]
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
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x80000008002000800200000000000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x80020000000 x.2 = true → ¬a x.1.1 x.1.2)) → False

def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let c : Nat → Fin 24 := Fin.ofNat 24
  let a := fun x y => G.Adj (c x) (c y)
  let L := univ.filter fun v : Fin 24 => v.1 < 10
  let R := univ.filter fun v : Fin 24 => 10 ≤ v.1
  let fc := fun (v : Fin 24) S => (S.filter (G.Adj v)).card
  let eb := fun w x y : Nat => (x != y) && w.testBit (max x y * (max x y - 1) / 2 + min x y)
  let r := List.range; let g := fun k n => (r n).map (k + ·)
  let bk := [(2,8,11836064),(10,7,944204),(17,7,432800)]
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
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x80000000002000800200000000000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x8000000000000080020000000 x.2 = true → ¬a x.1.1 x.1.2)) → False

def H4 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let c : Nat → Fin 24 := Fin.ofNat 24
  let a := fun x y => G.Adj (c x) (c y)
  let L := univ.filter fun v : Fin 24 => v.1 < 10
  let R := univ.filter fun v : Fin 24 => 10 ≤ v.1
  let fc := fun (v : Fin 24) S => (S.filter (G.Adj v)).card
  let eb := fun w x y : Nat => (x != y) && w.testBit (max x y * (max x y - 1) / 2 + min x y)
  let r := List.range; let g := fun k n => (r n).map (k + ·)
  let bk := [(2,8,11836064),(10,7,944204),(17,7,432800)]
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
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x80000000000000800200000000000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x2000000000080020000000 x.2 = true → ¬a x.1.1 x.1.2)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
  classical
  intro h1 h2 h3 h4 w hw G _ hK4 hI5 L R noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj
  simp only [List.mem_singleton] at hw; subst hw
  have hM : Model 944204 432800 G := mkModel 944204 432800 G hK4 hI5 noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj
  obtain ⟨σ0, hσ0_ok, hσ0_min⟩ := exists_lexmin_orbit hM
  let G' := G.comap σ0
  have hM' : Model 944204 432800 G' := Model_comap hM hσ0_ok
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 432800 τ →
      scoreFromPerm G' 1 0 freeEdgesSym ≤ scoreFromPerm G' τ 0 freeEdgesSym := by
    intro τ hτ
    have h1 := hσ0_min τ hτ
    have hg1 : ∀ (xs : List (Nat × Nat)) (acc : Nat), scoreFromPerm G' 1 acc xs = scoreFromPerm G σ0 acc xs := by
      intro xs; induction xs with | nil => intro _; rfl | cons _ _ ih => intro _; simp only [scoreFromPerm]; exact ih _
    have hg2 : ∀ (xs : List (Nat × Nat)) (acc : Nat), scoreFromPerm G' τ acc xs = scoreFromPerm G (σ0 * τ) acc xs := by
      intro xs; induction xs with | nil => intro _; rfl | cons _ _ ih => intro _; simp only [scoreFromPerm]; exact ih _
    rw [hg1 freeEdgesSym 0, hg2 freeEdgesSym 0]; exact h1
  have hMinC : ∀ s : Equiv.Perm (Fin 24), s 0 = 0 → s 1 = 1 →
      (∀ p ∈ [(2,8,11836064),(10,7,944204),(17,7,432800)],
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
    refine h1 G' (Model.noK4 hM') (Model.noI5 hM') (Model.noTri hM') (Model.outR hM') (Model.adj01 hM')
      (model_not0M hM')
      (model_0AB hM')
      (fun v hv => Model.degL hM' v (Finset.mem_filter.mp hv).2)
      (fun u hu => Model.degR hM' u (Finset.mem_filter.mp hu).2)
      (model_common01 hM')
      (model_of_compact hM')
      (fun s hs0 hs1 hblk => by dsimp only; rw [← scoreFromPerm_foldl_eq, ← scoreFromPerm_foldl_eq]; exact hMinC s hs0 hs1 hblk)
      (by
        have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x80000000000 y.2 = true → y.2 ∈ ([43] : List Nat) := by decide +kernel
        have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x0 y.2 = true → y.2 ∈ ([] : List Nat) := by decide +kernel
        intro x hx
        refine ⟨fun ht => ?_, fun ht => ?_⟩
        · have hm := htp x hx ht
          rcases List.mem_cons.mp hm with heq | hm
          · have hxy : x.1 = (3, 17) := by
              have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
              exact hdet x hx heq
            dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_1
          cases hm
        · cases (htn x hx ht)
      )
  ·
    by_cases he_2 : G'.Adj (vertex 2) (vertex 17)
    ·
      refine inl_0 hM' hMin' (by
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
            rw [hxy]; exact he_2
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
      by_cases he_3 : G'.Adj (vertex 4) (vertex 17)
      ·
        by_cases he_4 : G'.Adj (vertex 5) (vertex 17)
        ·
          by_cases he_5 : G'.Adj (vertex 9) (vertex 17)
          ·
            by_cases he_6 : G'.Adj (vertex 6) (vertex 17)
            ·
              by_cases he_7 : G'.Adj (vertex 7) (vertex 17)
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
                    have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x80000008002000800200000000000000 y.2 = true → y.2 ∈ ([57, 71, 127, 85, 99] : List Nat) := by decide +kernel
                    have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x80020000000 y.2 = true → y.2 ∈ ([43, 29] : List Nat) := by decide +kernel
                    intro x hx
                    refine ⟨fun ht => ?_, fun ht => ?_⟩
                    · have hm := htp x hx ht
                      rcases List.mem_cons.mp hm with heq | hm
                      · have hxy : x.1 = (4, 17) := by
                          have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 57 → y.1 = (4, 17) := by decide +kernel
                          exact hdet x hx heq
                        dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_3
                      rcases List.mem_cons.mp hm with heq | hm
                      · have hxy : x.1 = (5, 17) := by
                          have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 71 → y.1 = (5, 17) := by decide +kernel
                          exact hdet x hx heq
                        dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_4
                      rcases List.mem_cons.mp hm with heq | hm
                      · have hxy : x.1 = (9, 17) := by
                          have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 127 → y.1 = (9, 17) := by decide +kernel
                          exact hdet x hx heq
                        dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_5
                      rcases List.mem_cons.mp hm with heq | hm
                      · have hxy : x.1 = (6, 17) := by
                          have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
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
                      · have hxy : x.1 = (3, 17) := by
                          have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                          exact hdet x hx heq
                        dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_1
                      rcases List.mem_cons.mp hm with heq | hm
                      · have hxy : x.1 = (2, 17) := by
                          have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                          exact hdet x hx heq
                        dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_2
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
                    have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x80000000002000800200000000000000 y.2 = true → y.2 ∈ ([57, 71, 127, 85] : List Nat) := by decide +kernel
                    have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x8000000000000080020000000 y.2 = true → y.2 ∈ ([43, 29, 99] : List Nat) := by decide +kernel
                    intro x hx
                    refine ⟨fun ht => ?_, fun ht => ?_⟩
                    · have hm := htp x hx ht
                      rcases List.mem_cons.mp hm with heq | hm
                      · have hxy : x.1 = (4, 17) := by
                          have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 57 → y.1 = (4, 17) := by decide +kernel
                          exact hdet x hx heq
                        dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_3
                      rcases List.mem_cons.mp hm with heq | hm
                      · have hxy : x.1 = (5, 17) := by
                          have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 71 → y.1 = (5, 17) := by decide +kernel
                          exact hdet x hx heq
                        dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_4
                      rcases List.mem_cons.mp hm with heq | hm
                      · have hxy : x.1 = (9, 17) := by
                          have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 127 → y.1 = (9, 17) := by decide +kernel
                          exact hdet x hx heq
                        dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_5
                      rcases List.mem_cons.mp hm with heq | hm
                      · have hxy : x.1 = (6, 17) := by
                          have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
                          exact hdet x hx heq
                        dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_6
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
                        dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_2
                      rcases List.mem_cons.mp hm with heq | hm
                      · have hxy : x.1 = (7, 17) := by
                          have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 99 → y.1 = (7, 17) := by decide +kernel
                          exact hdet x hx heq
                        dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_7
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
                  have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x80000000000000800200000000000000 y.2 = true → y.2 ∈ ([57, 71, 127] : List Nat) := by decide +kernel
                  have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x2000000000080020000000 y.2 = true → y.2 ∈ ([43, 29, 85] : List Nat) := by decide +kernel
                  intro x hx
                  refine ⟨fun ht => ?_, fun ht => ?_⟩
                  · have hm := htp x hx ht
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (4, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 57 → y.1 = (4, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_3
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (5, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 71 → y.1 = (5, 17) := by decide +kernel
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
                    · have hxy : x.1 = (3, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_1
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (2, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_2
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (6, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_6
                    cases hm
                )
          ·
            refine inl_3 hM' hMin' (by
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
                  rw [hxy]; exact he_3
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (5, 17) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 71 → y.1 = (5, 17) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_4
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
                  rw [hxy]; exact he_2
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (9, 17) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 127 → y.1 = (9, 17) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_5
                cases hm
            )
        ·
          refine inl_2 hM' hMin' (by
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
                rw [hxy]; exact he_3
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
                rw [hxy]; exact he_2
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (5, 17) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 71 → y.1 = (5, 17) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_4
              cases hm
          )
      ·
        refine inl_1 hM' hMin' (by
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
              rw [hxy]; exact he_2
            rcases List.mem_cons.mp hm with heq | hm
            · have hxy : x.1 = (4, 17) := by
                have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 57 → y.1 = (4, 17) := by decide +kernel
                exact hdet x hx heq
              rw [hxy]; exact he_3
            cases hm
        )

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
