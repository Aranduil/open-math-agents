import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1

open Finset SimpleGraph
open private Model Model.noK4 Model.noI5 Model.noTri Model.outR Model.adj01 Model.degL Model.degR mkModel feCanon feCanon_eq fsCanon fsCanon_eq ofNat_eq_vertex model_of_compact permOK_of_compact compact_permOK scoreFromPerm_foldl_eq filter_01_card model_not0M model_0AB model_common01 exists_lexmin_orbit Model_comap PermOK scoreFromPerm freeEdgesSym freeEdgeList vertex refuteCubeTree_sound CTree from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_0 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 944204 105120 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 105120 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x40000000000000008002000000000080000000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x80020000000000000000000020000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 3, 2, 5, 4, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (2,1)] [43, 85, 99, 162] [29, 127, 113] (CTree.leaf 6 6 63 63 14 14 [0x526910005a49100056491000526810, 0x5a69200056492000568910005a6910, 0xb4482010ac4820109c4820100568920, 0xb5222010ace22010a4a220109ca2201, 0xa45280109c528010a4a240109c50401, 0xb5229010ace29010a4a290109ca2901, 0x57c0000056c000005640b562901, 0xee000005b4000005ac00000594, 0x38e000003fe] [0xc60216a011039f0c66440211175461006e018b1c948602018238601a82179a01b89a75a01b89a71a02269b6c086069a, 0x11020406a16e028d7c26570c830200180f1008626e011850605344520c04086059840e]) (by decide) (by decide +kernel)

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
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x40000000000020008002000800000080000000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x80000000000000000000000020000000 x.2 = true → ¬a x.1.1 x.1.2)) → False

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
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x40000000000020008002000000000080000000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x80000000000000800000000020000000 x.2 = true → ¬a x.1.1 x.1.2)) → False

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
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x8002000000000080000000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x40000000080000000000000000000000020000000 x.2 = true → ¬a x.1.1 x.1.2)) → False

theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro h1 h2 h3 G _ hK4 hI5 c a L R fc eb r g bk fe m sc noTri outR h01 h0M h0AB hdegL hdegR h01le3 hblk hMin hCube0
  have hM : Model 944204 105120 G := mkModel 944204 105120 G hK4 hI5 noTri outR h01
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
      have hb := hblk (17,7,105120) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) i j hij
      dsimp only [a, c, eb] at hb
      rw [bne_iff_ne.mpr (Nat.ne_of_lt hij), Bool.true_and, max_eq_right (Nat.le_of_lt hij), min_eq_left (Nat.le_of_lt hij)] at hb
      rw [hi, hj]; exact hb)
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 105120 τ →
      scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym := by
    intro τ hτ
    have hle := hMin τ hτ.1 hτ.2.1 (compact_permOK hτ)
    have hle' : scoreFromPerm G 1 0 fsCanon ≤ scoreFromPerm G τ 0 fsCanon := by
      rw [scoreFromPerm_foldl_eq, scoreFromPerm_foldl_eq]; exact hle
    rw [fsCanon_eq] at hle'; exact hle'
  have hMinC : ∀ s : Equiv.Perm (Fin 24), s 0 = 0 → s 1 = 1 →
      (∀ p ∈ [(2,8,11836064),(10,7,944204),(17,7,105120)],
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
  have hCube : ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x8002000000000080000000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x80000000000000000000000020000000 x.2 = true → ¬ a x.1.1 x.1.2) := hCube0
  by_cases he_1 : G.Adj (vertex 14) (vertex 17)
  ·
    by_cases he_2 : G.Adj (vertex 8) (vertex 17)
    ·
      by_cases he_3 : G.Adj (vertex 5) (vertex 17)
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
            have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x40000000000020008002000800000080000000000 y.2 = true → Nat.testBit 0x8002000000000080000000000 y.2 = true ∨ y.2 ∈ ([162, 113, 71] : List Nat) := by decide +kernel
            have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x80000000000000000000000020000000 y.2 = true → Nat.testBit 0x80000000000000000000000020000000 y.2 = true ∨ y.2 ∈ ([] : List Nat) := by decide +kernel
            intro x hx
            refine ⟨fun ht => ?_, fun ht => ?_⟩
            · rcases htp x hx ht with h0 | hm
              · exact (hCube x hx).1 h0
              ·
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (14, 17) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 162 → y.1 = (14, 17) := by decide +kernel
                    exact hdet x hx heq
                  change G.Adj (vertex x.1.1) (vertex x.1.2); rw [hxy]; exact he_1
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (8, 17) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 113 → y.1 = (8, 17) := by decide +kernel
                    exact hdet x hx heq
                  change G.Adj (vertex x.1.1) (vertex x.1.2); rw [hxy]; exact he_2
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (5, 17) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 71 → y.1 = (5, 17) := by decide +kernel
                    exact hdet x hx heq
                  change G.Adj (vertex x.1.1) (vertex x.1.2); rw [hxy]; exact he_3
                cases hm
            · rcases htn x hx ht with h0 | hm
              · exact (hCube x hx).2 h0
              · cases hm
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
            have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x40000000000020008002000000000080000000000 y.2 = true → Nat.testBit 0x8002000000000080000000000 y.2 = true ∨ y.2 ∈ ([162, 113] : List Nat) := by decide +kernel
            have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x80000000000000800000000020000000 y.2 = true → Nat.testBit 0x80000000000000000000000020000000 y.2 = true ∨ y.2 ∈ ([71] : List Nat) := by decide +kernel
            intro x hx
            refine ⟨fun ht => ?_, fun ht => ?_⟩
            · rcases htp x hx ht with h0 | hm
              · exact (hCube x hx).1 h0
              ·
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (14, 17) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 162 → y.1 = (14, 17) := by decide +kernel
                    exact hdet x hx heq
                  change G.Adj (vertex x.1.1) (vertex x.1.2); rw [hxy]; exact he_1
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (8, 17) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 113 → y.1 = (8, 17) := by decide +kernel
                    exact hdet x hx heq
                  change G.Adj (vertex x.1.1) (vertex x.1.2); rw [hxy]; exact he_2
                cases hm
            · rcases htn x hx ht with h0 | hm
              · exact (hCube x hx).2 h0
              ·
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (5, 17) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 71 → y.1 = (5, 17) := by decide +kernel
                    exact hdet x hx heq
                  change ¬ G.Adj (vertex x.1.1) (vertex x.1.2); rw [hxy]; exact he_3
                cases hm
          )
    ·
      refine inl_0 hM hMin' (by
        change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x40000000000000008002000000000080000000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x80020000000000000000000020000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))
        have hCube : ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x8002000000000080000000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x80000000000000000000000020000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2)) := fun x hx => hCube0 x hx
        have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x40000000000000008002000000000080000000000 y.2 = true → Nat.testBit 0x8002000000000080000000000 y.2 = true ∨ y.2 ∈ ([162] : List Nat) := by decide +kernel
        have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x80020000000000000000000020000000 y.2 = true → Nat.testBit 0x80000000000000000000000020000000 y.2 = true ∨ y.2 ∈ ([113] : List Nat) := by decide +kernel
        intro x hx
        refine ⟨fun ht => ?_, fun ht => ?_⟩
        · rcases htp x hx ht with h0 | hm
          · exact (hCube x hx).1 h0
          ·
            rcases List.mem_cons.mp hm with heq | hm
            · have hxy : x.1 = (14, 17) := by
                have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 162 → y.1 = (14, 17) := by decide +kernel
                exact hdet x hx heq
              rw [hxy]; exact he_1
            cases hm
        · rcases htn x hx ht with h0 | hm
          · exact (hCube x hx).2 h0
          ·
            rcases List.mem_cons.mp hm with heq | hm
            · have hxy : x.1 = (8, 17) := by
                have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 113 → y.1 = (8, 17) := by decide +kernel
                exact hdet x hx heq
              rw [hxy]; exact he_2
            cases hm
      )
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
        have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x8002000000000080000000000 y.2 = true → Nat.testBit 0x8002000000000080000000000 y.2 = true ∨ y.2 ∈ ([] : List Nat) := by decide +kernel
        have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x40000000080000000000000000000000020000000 y.2 = true → Nat.testBit 0x80000000000000000000000020000000 y.2 = true ∨ y.2 ∈ ([162] : List Nat) := by decide +kernel
        intro x hx
        refine ⟨fun ht => ?_, fun ht => ?_⟩
        · rcases htp x hx ht with h0 | hm
          · exact (hCube x hx).1 h0
          · cases hm
        · rcases htn x hx ht with h0 | hm
          · exact (hCube x hx).2 h0
          ·
            rcases List.mem_cons.mp hm with heq | hm
            · have hxy : x.1 = (14, 17) := by
                have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 162 → y.1 = (14, 17) := by decide +kernel
                exact hdet x hx heq
              change ¬ G.Adj (vertex x.1.1) (vertex x.1.2); rw [hxy]; exact he_1
            cases hm
      )

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
