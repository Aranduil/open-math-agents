import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1

open Finset SimpleGraph


private def felLit : List (Nat × Nat) := [(1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (1,20), (1,21), (1,22), (1,23), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15), (2,16), (2,17), (2,18), (2,19), (2,20), (2,21), (2,22), (2,23), (3,10), (3,11), (3,12), (3,13), (3,14), (3,15), (3,16), (3,17), (3,18), (3,19), (3,20), (3,21), (3,22), (3,23), (4,10), (4,11), (4,12), (4,13), (4,14), (4,15), (4,16), (4,17), (4,18), (4,19), (4,20), (4,21), (4,22), (4,23), (5,10), (5,11), (5,12), (5,13), (5,14), (5,15), (5,16), (5,17), (5,18), (5,19), (5,20), (5,21), (5,22), (5,23), (6,10), (6,11), (6,12), (6,13), (6,14), (6,15), (6,16), (6,17), (6,18), (6,19), (6,20), (6,21), (6,22), (6,23), (7,10), (7,11), (7,12), (7,13), (7,14), (7,15), (7,16), (7,17), (7,18), (7,19), (7,20), (7,21), (7,22), (7,23), (8,10), (8,11), (8,12), (8,13), (8,14), (8,15), (8,16), (8,17), (8,18), (8,19), (8,20), (8,21), (8,22), (8,23), (9,10), (9,11), (9,12), (9,13), (9,14), (9,15), (9,16), (9,17), (9,18), (9,19), (9,20), (9,21), (9,22), (9,23), (10,17), (10,18), (10,19), (10,20), (10,21), (10,22), (10,23), (11,17), (11,18), (11,19), (11,20), (11,21), (11,22), (11,23), (12,17), (12,18), (12,19), (12,20), (12,21), (12,22), (12,23), (13,17), (13,18), (13,19), (13,20), (13,21), (13,22), (13,23), (14,17), (14,18), (14,19), (14,20), (14,21), (14,22), (14,23), (15,17), (15,18), (15,19), (15,20), (15,21), (15,22), (15,23), (16,17), (16,18), (16,19), (16,20), (16,21), (16,22), (16,23)]

private def fesLit : List (Nat × Nat) := [(10,17), (11,17), (12,17), (13,17), (14,17), (15,17), (16,17), (2,17), (3,17), (4,17), (5,17), (6,17), (7,17), (8,17), (9,17), (1,17), (10,18), (11,18), (12,18), (13,18), (14,18), (15,18), (16,18), (2,18), (3,18), (4,18), (5,18), (6,18), (7,18), (8,18), (9,18), (1,18), (10,19), (11,19), (12,19), (13,19), (14,19), (15,19), (16,19), (2,19), (3,19), (4,19), (5,19), (6,19), (7,19), (8,19), (9,19), (1,19), (10,20), (11,20), (12,20), (13,20), (14,20), (15,20), (16,20), (2,20), (3,20), (4,20), (5,20), (6,20), (7,20), (8,20), (9,20), (1,20), (10,21), (11,21), (12,21), (13,21), (14,21), (15,21), (16,21), (2,21), (3,21), (4,21), (5,21), (6,21), (7,21), (8,21), (9,21), (1,21), (10,22), (11,22), (12,22), (13,22), (14,22), (15,22), (16,22), (2,22), (3,22), (4,22), (5,22), (6,22), (7,22), (8,22), (9,22), (1,22), (10,23), (11,23), (12,23), (13,23), (14,23), (15,23), (16,23), (2,23), (3,23), (4,23), (5,23), (6,23), (7,23), (8,23), (9,23), (1,23), (2,10), (3,10), (4,10), (5,10), (6,10), (7,10), (8,10), (9,10), (1,10), (2,11), (3,11), (4,11), (5,11), (6,11), (7,11), (8,11), (9,11), (1,11), (2,12), (3,12), (4,12), (5,12), (6,12), (7,12), (8,12), (9,12), (1,12), (2,13), (3,13), (4,13), (5,13), (6,13), (7,13), (8,13), (9,13), (1,13), (2,14), (3,14), (4,14), (5,14), (6,14), (7,14), (8,14), (9,14), (1,14), (2,15), (3,15), (4,15), (5,15), (6,15), (7,15), (8,15), (9,15), (1,15), (2,16), (3,16), (4,16), (5,16), (6,16), (7,16), (8,16), (9,16), (1,16), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9)]

private def edgeBitC (w i j : Nat) : Bool :=
  (i != j) && w.testBit (max i j * (max i j - 1) / 2 + min i j)

private def ModelProp (aw bw : Nat) (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj] : Prop :=
  G.CliqueFree 4 ∧
  Gᶜ.CliqueFree 5 ∧
  (∀ S ⊆ univ.filter (fun v : Fin 24 => v.val < 10), ¬ G.IsNClique 3 S) ∧
  (∀ S ⊆ univ.filter (fun v : Fin 24 => 10 ≤ v.val), ¬ Gᶜ.IsNClique 4 S) ∧
  G.Adj 0 1 ∧
  (∀ x : Fin 24, 2 ≤ x.val → x.val < 10 → ¬ G.Adj 0 x) ∧
  (∀ v : Fin 24, v.val < 10 →
    1 ≤ ((univ.filter (fun u : Fin 24 => u.val < 10)).filter (G.Adj v)).card ∧
    ((univ.filter (fun u : Fin 24 => u.val < 10)).filter (G.Adj v)).card ≤ 4 ∧
    ((univ.filter (fun u : Fin 24 => 10 ≤ u.val)).filter (G.Adj v)).card ≤ 8 ∧
    7 ≤ G.degree v) ∧
  (∀ u : Fin 24, 10 ≤ u.val →
    5 ≤ ((univ.filter (fun v : Fin 24 => 10 ≤ v.val)).filter (G.Adj u)).card ∧
    ((univ.filter (fun v : Fin 24 => 10 ≤ v.val)).filter (G.Adj u)).card ≤ 8 ∧
    2 ≤ ((univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj u)).card ∧
    ((univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj u)).card ≤ 8 ∧
    7 ≤ G.degree u ∧ G.degree u ≤ 13) ∧
  ((univ.filter (fun v : Fin 24 => 10 ≤ v.val)).filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card ≤ 3 ∧
  (∃ x : Fin 24, 2 ≤ x.val ∧ x.val < 10 ∧
    8 ≤ ((univ.filter (fun u : Fin 24 => 10 ≤ u.val)).filter (fun u => G.Adj 0 u ∨ G.Adj x u)).card) ∧
  (∀ i : Fin 7, G.Adj 0 ⟨10 + i.val, by omega⟩) ∧
  (∀ j : Fin 7, ¬ G.Adj 0 ⟨17 + j.val, by omega⟩) ∧
  (∀ i j : Fin 8, i < j →
    (G.Adj ⟨2 + i.val, by omega⟩ ⟨2 + j.val, by omega⟩ ↔ (15062688 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) ∧
  (∀ i j : Fin 7, i < j →
    (G.Adj ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩ ↔ aw.testBit (j.val*(j.val-1)/2+i.val) = true)) ∧
  (∀ i j : Fin 7, i < j →
    (G.Adj ⟨17 + i.val, by omega⟩ ⟨17 + j.val, by omega⟩ ↔ bw.testBit (j.val*(j.val-1)/2+i.val) = true))

private def PermOKProp (aw bw : Nat) (σ : Equiv.Perm (Fin 24)) : Prop :=
  σ 0 = 0 ∧ σ 1 = 1 ∧
  (∀ x : Fin 24, 2 ≤ x.val ∧ x.val < 10 → 2 ≤ (σ x).val ∧ (σ x).val < 10) ∧
  (∀ x : Fin 24, 10 ≤ x.val ∧ x.val < 17 → 10 ≤ (σ x).val ∧ (σ x).val < 17) ∧
  (∀ x : Fin 24, 17 ≤ x.val ∧ x.val < 24 → 17 ≤ (σ x).val ∧ (σ x).val < 24) ∧
  (∀ i j : Fin 8, edgeBitC 15062688 i.val j.val =
    edgeBitC 15062688 ((σ ⟨(2 + i.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 2) ((σ ⟨(2 + j.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 2)) ∧
  (∀ i j : Fin 7, edgeBitC aw i.val j.val =
    edgeBitC aw ((σ ⟨(10 + i.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 10) ((σ ⟨(10 + j.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 10)) ∧
  (∀ i j : Fin 7, edgeBitC bw i.val j.val =
    edgeBitC bw ((σ ⟨(17 + i.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 17) ((σ ⟨(17 + j.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 17))

private def evalFreeC (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj] (k : Nat) : Bool :=
  match felLit[k]? with
  | none => false
  | some (i, j) => decide (G.Adj ⟨i % 24, Nat.mod_lt _ (by decide)⟩ ⟨j % 24, Nat.mod_lt _ (by decide)⟩)

private def scoreFoldC (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin 24)) : Nat :=
  fesLit.foldl (fun acc pr =>
    2 * acc + if G.Adj (σ ⟨pr.1 % 24, Nat.mod_lt _ (by decide)⟩) (σ ⟨pr.2 % 24, Nat.mod_lt _ (by decide)⟩) then 1 else 0) 0

private def CaseMin (aw bw : Nat) (cube : List (Nat × Bool)) : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    ModelProp aw bw G →
    (∀ τ : Equiv.Perm (Fin 24), PermOKProp aw bw τ → scoreFoldC G 1 ≤ scoreFoldC G τ) →
    (∀ p ∈ cube, p.1 < 183 ∧ evalFreeC G p.1 = p.2) →
    False

private inductive FTree
  | hit (idx : Nat)
  | node (v : Nat) (pos neg : FTree)

private def fPaths (path : List (Nat × Bool)) : FTree → List (Nat × List (Nat × Bool))
  | .hit idx => [(idx, path)]
  | .node v pos neg => fPaths (path ++ [(v, true)]) pos ++ fPaths (path ++ [(v, false)]) neg

private def ftOK : FTree → Bool
  | .hit _ => true
  | .node v pos neg => (v < 183) && ftOK pos && ftOK neg

private lemma coversFTree (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj] :
    ∀ (tr : FTree) (path : List (Nat × Bool)),
      ftOK tr = true →
      (∀ p ∈ path, p.1 < 183 ∧ evalFreeC G p.1 = p.2) →
      ∃ q ∈ fPaths path tr, ∀ p ∈ q.2, p.1 < 183 ∧ evalFreeC G p.1 = p.2
  | .hit idx, path, _, hp => ⟨(idx, path), List.mem_cons_self, hp⟩
  | .node v pos neg, path, hok, hp => by
    simp only [ftOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    cases hv : evalFreeC G v
    · have hp' : ∀ p ∈ path ++ [(v, false)], p.1 < 183 ∧ evalFreeC G p.1 = p.2 := fun p hp0 => by
        rcases List.mem_append.mp hp0 with hp0 | hp0
        · exact hp p hp0
        · obtain rfl := List.mem_singleton.mp hp0; exact ⟨hok.1.1, hv⟩
      obtain ⟨q, hq, hqok⟩ := coversFTree G neg (path ++ [(v, false)]) hok.2 hp'
      exact ⟨q, List.mem_append_right _ hq, hqok⟩
    · have hp' : ∀ p ∈ path ++ [(v, true)], p.1 < 183 ∧ evalFreeC G p.1 = p.2 := fun p hp0 => by
        rcases List.mem_append.mp hp0 with hp0 | hp0
        · exact hp p hp0
        · obtain rfl := List.mem_singleton.mp hp0; exact ⟨hok.1.1, hv⟩
      obtain ⟨q, hq, hqok⟩ := coversFTree G pos (path ++ [(v, true)]) hok.1.2 hp'
      exact ⟨q, List.mem_append_left _ hq, hqok⟩

private def myFTree : FTree := (.node 127 (.node 58 (.node 137 (.hit 2) (.hit 3)) (.hit 1)) (.hit 0))

private def pCube : List (Nat × Bool) := [(57, true), (29, false), (30, true), (32, true), (71, true), (43, true), (85, true), (113, true), (99, true)]

def H1 : Prop := CaseMin 746529 1788704 [(57, true), (29, false), (30, true), (32, true), (71, true), (43, true), (85, true), (113, true), (99, true), (127, false)]

def H2 : Prop := CaseMin 746529 1788704 [(57, true), (29, false), (30, true), (32, true), (71, true), (43, true), (85, true), (113, true), (99, true), (127, true), (58, false)]

def H3 : Prop := CaseMin 746529 1788704 [(57, true), (29, false), (30, true), (32, true), (71, true), (43, true), (85, true), (113, true), (99, true), (127, true), (58, true), (137, true)]

def H4 : Prop := CaseMin 746529 1788704 [(57, true), (29, false), (30, true), (32, true), (71, true), (43, true), (85, true), (113, true), (99, true), (127, true), (58, true), (137, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 G _ hMp hMin hCube
  have htok : ftOK myFTree = true := by decide
  obtain ⟨q, hqmem, hqok⟩ := coversFTree G myFTree pCube htok hCube
  have htab : ∀ x ∈ fPaths pCube myFTree, x ∈ ([(0, [(57, true), (29, false), (30, true), (32, true), (71, true), (43, true), (85, true), (113, true), (99, true), (127, false)]), (1, [(57, true), (29, false), (30, true), (32, true), (71, true), (43, true), (85, true), (113, true), (99, true), (127, true), (58, false)]), (2, [(57, true), (29, false), (30, true), (32, true), (71, true), (43, true), (85, true), (113, true), (99, true), (127, true), (58, true), (137, true)]), (3, [(57, true), (29, false), (30, true), (32, true), (71, true), (43, true), (85, true), (113, true), (99, true), (127, true), (58, true), (137, false)])] : List (Nat × List (Nat × Bool))) := by decide +kernel
  have hmem := htab q hqmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact h1 G hMp hMin hqok
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact h2 G hMp hMin hqok
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact h3 G hMp hMin hqok
  obtain rfl := List.mem_singleton.mp hmem
  exact h4 G hMp hMin hqok

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
