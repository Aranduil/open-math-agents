import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1

open Finset SimpleGraph
open private Model Model.noK4 Model.noI5 Model.noTri Model.outR Model.adj01 Model.degL Model.degR mkModel feCanon feCanon_eq fsCanon fsCanon_eq ofNat_eq_vertex model_of_compact permOK_of_compact compact_permOK scoreFromPerm_foldl_eq filter_01_card model_not0M model_0AB model_common01 exists_lexmin_orbit Model_comap PermOK scoreFromPerm freeEdgesSym freeEdgeList vertex refuteCubeTree_sound CTree from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_0 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 666115 236192 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 666115 236192 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x80000000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x2000000000000000000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 4, 3, 6, 5], [1, 0, 5, 6, 4, 2, 3], [1, 5, 0, 4, 6, 3, 2], [2, 0, 6, 5, 3, 1, 4], [2, 6, 0, 3, 5, 4, 1], [3, 4, 5, 2, 0, 6, 1], [3, 5, 4, 0, 2, 1, 6], [4, 3, 6, 1, 0, 5, 2], [4, 6, 3, 0, 1, 2, 5], [5, 1, 3, 2, 6, 0, 4], [5, 3, 1, 6, 2, 4, 0], [6, 2, 4, 1, 5, 0, 3], [6, 4, 2, 5, 1, 3, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 4, 3, 5, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)] [43] [85] (CTree.leaf 2 2 3 63 1 3 [0x2ae0000015d00000004] [0xe5]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_1 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 666115 236192 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 666115 236192 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x2000000000080000000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x10000000000000000000000000000000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 4, 3, 6, 5], [1, 0, 5, 6, 4, 2, 3], [1, 5, 0, 4, 6, 3, 2], [2, 0, 6, 5, 3, 1, 4], [2, 6, 0, 3, 5, 4, 1], [3, 4, 5, 2, 0, 6, 1], [3, 5, 4, 0, 2, 1, 6], [4, 3, 6, 1, 0, 5, 2], [4, 6, 3, 0, 1, 2, 5], [5, 1, 3, 2, 6, 0, 4], [5, 3, 1, 6, 2, 4, 0], [6, 2, 4, 1, 5, 0, 3], [6, 4, 2, 5, 1, 3, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 4, 3, 5, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)] [43, 85] [136] (CTree.leaf 5 5 31 63 17 7 [0x5e3060005e2f58005e2c50005e2b50, 0x6b282005e3070005e2f68005e2e68, 0x6aa120006b18a0006a10a0004c382, 0xee400000cc400000aa400000884, 0x446000015440000132400001104] [0x8403220606be241996303a1221d84045ac50d804ca404c2004b9c04c6204bde04b5a09d12905273, 0x8183ca10044a08069708400916400d2d]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_2 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 666115 236192 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 666115 236192 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x14000000000002000000000080000000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x0 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 4, 3, 6, 5], [1, 0, 5, 6, 4, 2, 3], [1, 5, 0, 4, 6, 3, 2], [2, 0, 6, 5, 3, 1, 4], [2, 6, 0, 3, 5, 4, 1], [3, 4, 5, 2, 0, 6, 1], [3, 5, 4, 0, 2, 1, 6], [4, 3, 6, 1, 0, 5, 2], [4, 6, 3, 0, 1, 2, 5], [5, 1, 3, 2, 6, 0, 4], [5, 3, 1, 6, 2, 4, 0], [6, 2, 4, 1, 5, 0, 3], [6, 4, 2, 5, 1, 3, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 4, 3, 5, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)] [43, 85, 136, 134] [] (CTree.leaf 5 5 31 63 15 7 [0x5e3060005e2f58005e2c50005e2b50, 0x6b282005e3070005e2f68005e2e68, 0x8840006aa120006b18a0006a10a, 0x110400000ee400000cc400000aa4, 0x43500001324] [0x48a080726042019103031d020cca181af890e92020c4ac6904a31049ef049ad04a10049ce0498c, 0x89ee284024880393442]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_3 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 666115 236192 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 666115 236192 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x10000000000002000000000080000000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x10004000000000000000000000000000000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 4, 3, 6, 5], [1, 0, 5, 6, 4, 2, 3], [1, 5, 0, 4, 6, 3, 2], [2, 0, 6, 5, 3, 1, 4], [2, 6, 0, 3, 5, 4, 1], [3, 4, 5, 2, 0, 6, 1], [3, 5, 4, 0, 2, 1, 6], [4, 3, 6, 1, 0, 5, 2], [4, 6, 3, 0, 1, 2, 5], [5, 1, 3, 2, 6, 0, 4], [5, 3, 1, 6, 2, 4, 0], [6, 2, 4, 1, 5, 0, 3], [6, 4, 2, 5, 1, 3, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 4, 3, 5, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)] [43, 85, 136] [134, 148] (CTree.leaf 6 6 63 63 25 13 [0x4706300027063000170630000f063, 0x568b50005a6b5000526b50005a4b50, 0x568c50005a6c5000526c50005a4c50, 0x4390a00065b820006538200054382, 0x4c38a0006390a0005390a0004b90a, 0x5cb920006538a0005cb8a0005438a, 0x79c000007840000077400065392, 0x7f4000007dc000007c4000007ac, 0x15640000155c0000154c00000804, 0x4a6000004360000044500001574] [0x2e688b00b9cd2c06a82112cb01a98b1875cb02799aa0e3c861130648b02799aa0aa594962c83c80266a818a4a902869a, 0x78100108c74c01aa0c70c01aa1b3006a89c20806a89c10406a89c41006a89c30c02c68c702799aa1051518e347253180, 0x72c11a40401829a706588d2010019e18e5a4e3490c101aa269d94ca14e0c01818420031018010031017c100108c]) (by decide) (by decide +kernel)

def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let c : Nat → Fin 24 := Fin.ofNat 24
  let a := fun x y => G.Adj (c x) (c y)
  let L := univ.filter fun v : Fin 24 => v.1 < 10
  let R := univ.filter fun v : Fin 24 => 10 ≤ v.1
  let fc := fun (v : Fin 24) S => (S.filter (G.Adj v)).card
  let eb := fun w x y : Nat => (x != y) && w.testBit (max x y * (max x y - 1) / 2 + min x y)
  let r := List.range; let g := fun k n => (r n).map (k + ·)
  let bk := [(2,8,11836064),(10,7,666115),(17,7,236192)]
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
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x2000010010000000000002000000000080000000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x4000000000000000000000000000000000 x.2 = true → ¬a x.1.1 x.1.2)) → False

def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let c : Nat → Fin 24 := Fin.ofNat 24
  let a := fun x y => G.Adj (c x) (c y)
  let L := univ.filter fun v : Fin 24 => v.1 < 10
  let R := univ.filter fun v : Fin 24 => 10 ≤ v.1
  let fc := fun (v : Fin 24) S => (S.filter (G.Adj v)).card
  let eb := fun w x y : Nat => (x != y) && w.testBit (max x y * (max x y - 1) / 2 + min x y)
  let r := List.range; let g := fun k n => (r n).map (k + ·)
  let bk := [(2,8,11836064),(10,7,666115),(17,7,236192)]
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
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x10010000000000002000000000080000000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x2000000004000000000000000000000000000000000 x.2 = true → ¬a x.1.1 x.1.2)) → False

def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let c : Nat → Fin 24 := Fin.ofNat 24
  let a := fun x y => G.Adj (c x) (c y)
  let L := univ.filter fun v : Fin 24 => v.1 < 10
  let R := univ.filter fun v : Fin 24 => 10 ≤ v.1
  let fc := fun (v : Fin 24) S => (S.filter (G.Adj v)).card
  let eb := fun w x y : Nat => (x != y) && w.testBit (max x y * (max x y - 1) / 2 + min x y)
  let r := List.range; let g := fun k n => (r n).map (k + ·)
  let bk := [(2,8,11836064),(10,7,666115),(17,7,236192)]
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

theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  classical
  intro h1 h2 h3 w hw G _ hK4 hI5 L R noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj
  simp only [List.mem_singleton] at hw; subst hw
  have hM : Model 666115 236192 G := mkModel 666115 236192 G hK4 hI5 noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj
  obtain ⟨σ0, hσ0_ok, hσ0_min⟩ := exists_lexmin_orbit hM
  let G' := G.comap σ0
  have hM' : Model 666115 236192 G' := Model_comap hM hσ0_ok
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PermOK 666115 236192 τ →
      scoreFromPerm G' 1 0 freeEdgesSym ≤ scoreFromPerm G' τ 0 freeEdgesSym := by
    intro τ hτ
    have h1 := hσ0_min τ hτ
    have hg1 : ∀ (xs : List (Nat × Nat)) (acc : Nat), scoreFromPerm G' 1 acc xs = scoreFromPerm G σ0 acc xs := by
      intro xs; induction xs with | nil => intro _; rfl | cons _ _ ih => intro _; simp only [scoreFromPerm]; exact ih _
    have hg2 : ∀ (xs : List (Nat × Nat)) (acc : Nat), scoreFromPerm G' τ acc xs = scoreFromPerm G (σ0 * τ) acc xs := by
      intro xs; induction xs with | nil => intro _; rfl | cons _ _ ih => intro _; simp only [scoreFromPerm]; exact ih _
    rw [hg1 freeEdgesSym 0, hg2 freeEdgesSym 0]; exact h1
  have hMinC : ∀ s : Equiv.Perm (Fin 24), s 0 = 0 → s 1 = 1 →
      (∀ p ∈ [(2,8,11836064),(10,7,666115),(17,7,236192)],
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
      by_cases he_3 : G'.Adj (vertex 10) (vertex 19)
      ·
        by_cases he_4 : G'.Adj (vertex 10) (vertex 17)
        ·
          refine inl_2 hM' hMin' (by
            change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x14000000000002000000000080000000000 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x0 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
            have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x14000000000002000000000080000000000 y.2 = true → y.2 ∈ ([43, 85, 136, 134] : List Nat) := by decide +kernel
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
              · have hxy : x.1 = (10, 19) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 136 → y.1 = (10, 19) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_3
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (10, 17) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 134 → y.1 = (10, 17) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_4
              cases hm
            · cases (htn x hx ht)
          )
        ·
          by_cases he_5 : G'.Adj (vertex 12) (vertex 17)
          ·
            by_cases he_6 : G'.Adj (vertex 15) (vertex 17)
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
                  have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x2000010010000000000002000000000080000000000 y.2 = true → y.2 ∈ ([43, 85, 136, 148, 169] : List Nat) := by decide +kernel
                  have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x4000000000000000000000000000000000 y.2 = true → y.2 ∈ ([134] : List Nat) := by decide +kernel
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
                    · have hxy : x.1 = (10, 19) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 136 → y.1 = (10, 19) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_3
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (12, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 148 → y.1 = (12, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_5
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (15, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 169 → y.1 = (15, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_6
                    cases hm
                  · have hm := htn x hx ht
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (10, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 134 → y.1 = (10, 17) := by decide +kernel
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
                  have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x10010000000000002000000000080000000000 y.2 = true → y.2 ∈ ([43, 85, 136, 148] : List Nat) := by decide +kernel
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
                    · have hxy : x.1 = (10, 19) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 136 → y.1 = (10, 19) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_3
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (12, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 148 → y.1 = (12, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_5
                    cases hm
                  · have hm := htn x hx ht
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (10, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 134 → y.1 = (10, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_4
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (15, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 169 → y.1 = (15, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_6
                    cases hm
                )
          ·
            refine inl_3 hM' hMin' (by
              change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x10000000000002000000000080000000000 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x10004000000000000000000000000000000000 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
              have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x10000000000002000000000080000000000 y.2 = true → y.2 ∈ ([43, 85, 136] : List Nat) := by decide +kernel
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
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (10, 19) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 136 → y.1 = (10, 19) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_3
                cases hm
              · have hm := htn x hx ht
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (10, 17) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 134 → y.1 = (10, 17) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_4
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (12, 17) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 148 → y.1 = (12, 17) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_5
                cases hm
            )
      ·
        refine inl_1 hM' hMin' (by
          change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x2000000000080000000000 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x10000000000000000000000000000000000 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
          have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x2000000000080000000000 y.2 = true → y.2 ∈ ([43, 85] : List Nat) := by decide +kernel
          have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x10000000000000000000000000000000000 y.2 = true → y.2 ∈ ([136] : List Nat) := by decide +kernel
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
            · have hxy : x.1 = (10, 19) := by
                have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 136 → y.1 = (10, 19) := by decide +kernel
                exact hdet x hx heq
              rw [hxy]; exact he_3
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
    refine h3 G' (Model.noK4 hM') (Model.noI5 hM') (Model.noTri hM') (Model.outR hM') (Model.adj01 hM')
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

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
