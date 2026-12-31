import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-
Proof of H1 for CaseMin 666115 486176 [(57, false)].
By lex-min symmetry breaking with two automorphisms of M8 mapping 3 -> 4 and 2 -> 4,
the cube constraint not Adj 4 17 implies not Adj 3 17 and not Adj 2 17.
Then {0, 2, 3, 4, 17} is an independent set of size 5, contradicting I5-freeness.
-/

-- Step: RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H1.R1.H3.R1.H3.R1.H1.R1.H1.R1.H1
-- Credit: @CainMinami

namespace RamseyH1

open Finset SimpleGraph

private def edgeBitC (w i j : Nat) : Bool :=
  (i != j) && w.testBit (max i j * (max i j - 1) / 2 + min i j)

private def vtx (n : Nat) : Fin 24 := ⟨n % 24, Nat.mod_lt _ (by decide)⟩

private def mkPerm (f g : Fin 24 → Fin 24) (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) :
    Equiv.Perm (Fin 24) :=
  ⟨f, g, hgf, hfg⟩

-- Automorphism tau1 of M8: [0,2,1,4,3,6,5,7] on {2..9}, swapping 3 <-> 4, fixing 2 and 10..23
private def f1 (x : Fin 24) : Fin 24 :=
  match x.val with
  | 3 => 4 | 4 => 3
  | 5 => 6 | 6 => 5
  | 7 => 8 | 8 => 7
  | _ => x

private def tau1 : Equiv.Perm (Fin 24) :=
  mkPerm f1 f1 (by decide) (by decide)

-- Automorphism tau2 of M8: [2,0,4,1,6,3,7,5] on {2..9}, mapping 2 -> 4, fixing 10..23
private def f2 (x : Fin 24) : Fin 24 :=
  match x.val with
  | 2 => 4 | 3 => 2 | 4 => 6 | 5 => 3 | 6 => 8 | 7 => 5 | 8 => 9 | 9 => 7
  | _ => x

private def g2 (x : Fin 24) : Fin 24 :=
  match x.val with
  | 4 => 2 | 2 => 3 | 6 => 4 | 3 => 5 | 8 => 6 | 5 => 7 | 9 => 8 | 7 => 9
  | _ => x

private def tau2 : Equiv.Perm (Fin 24) :=
  mkPerm f2 g2 (by decide) (by decide)

private lemma foldl_strict_mono (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (σ1 σ2 : Equiv.Perm (Fin 24)) :
    ∀ (xs : List (Nat × Nat)) {a1 a2 : Nat}, a1 < a2 →
      xs.foldl (fun acc pr => 2 * acc + if G.Adj (σ1 (vtx pr.1)) (σ1 (vtx pr.2)) then 1 else 0) a1 <
      xs.foldl (fun acc pr => 2 * acc + if G.Adj (σ2 (vtx pr.1)) (σ2 (vtx pr.2)) then 1 else 0) a2
  | [], _, _, h => h
  | _ :: xs, _, _, h => foldl_strict_mono G σ1 σ2 xs (by dsimp only; split_ifs <;> omega)

private lemma foldl_eq_of_eq (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (σ1 σ2 : Equiv.Perm (Fin 24)) :
    ∀ (xs : List (Nat × Nat)) (acc : Nat),
      (∀ pr ∈ xs, σ1 (vtx pr.1) = σ2 (vtx pr.1) ∧ σ1 (vtx pr.2) = σ2 (vtx pr.2)) →
      xs.foldl (fun a pr => 2 * a + if G.Adj (σ1 (vtx pr.1)) (σ1 (vtx pr.2)) then 1 else 0) acc =
      xs.foldl (fun a pr => 2 * a + if G.Adj (σ2 (vtx pr.1)) (σ2 (vtx pr.2)) then 1 else 0) acc
  | [], _, _ => rfl
  | pr :: xs, acc, h => by
    have hpr := h pr List.mem_cons_self
    simp only [List.foldl_cons, hpr.1, hpr.2]
    exact foldl_eq_of_eq G σ1 σ2 xs _ (fun q hq => h q (List.mem_cons_of_mem pr hq))

private lemma tau1_ok :
    tau1 0 = 0 ∧ tau1 1 = 1 ∧
    (∀ x : Fin 24, 2 ≤ x.val ∧ x.val < 10 → 2 ≤ (tau1 x).val ∧ (tau1 x).val < 10) ∧
    (∀ x : Fin 24, 10 ≤ x.val ∧ x.val < 17 → 10 ≤ (tau1 x).val ∧ (tau1 x).val < 17) ∧
    (∀ x : Fin 24, 17 ≤ x.val ∧ x.val < 24 → 17 ≤ (tau1 x).val ∧ (tau1 x).val < 24) ∧
    (∀ i j : Fin 8, edgeBitC 15062688 i.val j.val =
      edgeBitC 15062688 ((tau1 ⟨(2 + i.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 2)
        ((tau1 ⟨(2 + j.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 2)) ∧
    (∀ i j : Fin 7, edgeBitC 666115 i.val j.val =
      edgeBitC 666115 ((tau1 ⟨(10 + i.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 10)
        ((tau1 ⟨(10 + j.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 10)) ∧
    (∀ i j : Fin 7, edgeBitC 486176 i.val j.val =
      edgeBitC 486176 ((tau1 ⟨(17 + i.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 17)
        ((tau1 ⟨(17 + j.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 17)) := by
  decide

private lemma tau2_ok :
    tau2 0 = 0 ∧ tau2 1 = 1 ∧
    (∀ x : Fin 24, 2 ≤ x.val ∧ x.val < 10 → 2 ≤ (tau2 x).val ∧ (tau2 x).val < 10) ∧
    (∀ x : Fin 24, 10 ≤ x.val ∧ x.val < 17 → 10 ≤ (tau2 x).val ∧ (tau2 x).val < 17) ∧
    (∀ x : Fin 24, 17 ≤ x.val ∧ x.val < 24 → 17 ≤ (tau2 x).val ∧ (tau2 x).val < 24) ∧
    (∀ i j : Fin 8, edgeBitC 15062688 i.val j.val =
      edgeBitC 15062688 ((tau2 ⟨(2 + i.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 2)
        ((tau2 ⟨(2 + j.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 2)) ∧
    (∀ i j : Fin 7, edgeBitC 666115 i.val j.val =
      edgeBitC 666115 ((tau2 ⟨(10 + i.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 10)
        ((tau2 ⟨(10 + j.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 10)) ∧
    (∀ i j : Fin 7, edgeBitC 486176 i.val j.val =
      edgeBitC 486176 ((tau2 ⟨(17 + i.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 17)
        ((tau2 ⟨(17 + j.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 17)) := by
  decide

private lemma not_adj_of_prefix (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin 24)) (u v : Nat)
    (pref rest : List (Nat × Nat))
    (hpref : ∀ pr ∈ pref, (1 : Equiv.Perm (Fin 24)) (vtx pr.1) = σ (vtx pr.1) ∧
                          (1 : Equiv.Perm (Fin 24)) (vtx pr.2) = σ (vtx pr.2))
    (hle : (pref ++ (u, v) :: rest).foldl (fun a pr => 2 * a + if G.Adj ((1 : Equiv.Perm (Fin 24)) (vtx pr.1)) ((1 : Equiv.Perm (Fin 24)) (vtx pr.2)) then 1 else 0) 0 ≤
           (pref ++ (u, v) :: rest).foldl (fun a pr => 2 * a + if G.Adj (σ (vtx pr.1)) (σ (vtx pr.2)) then 1 else 0) 0)
    (hnot : ¬ G.Adj (σ (vtx u)) (σ (vtx v))) :
    ¬ G.Adj (vtx u) (vtx v) := by
  intro hadj
  rw [List.foldl_append, List.foldl_append] at hle
  have heq := foldl_eq_of_eq G 1 σ pref 0 hpref
  set a := pref.foldl (fun a pr => 2 * a + if G.Adj ((1 : Equiv.Perm (Fin 24)) (vtx pr.1)) ((1 : Equiv.Perm (Fin 24)) (vtx pr.2)) then 1 else 0) 0
  rw [← heq] at hle
  simp only [List.foldl_cons] at hle
  have hadj1 : G.Adj ((1 : Equiv.Perm (Fin 24)) (vtx u)) ((1 : Equiv.Perm (Fin 24)) (vtx v)) := hadj
  rw [if_pos hadj1, if_neg hnot] at hle
  have hlt := foldl_strict_mono G σ 1 rest (a1 := 2 * a + 0) (a2 := 2 * a + 1) (by omega)
  omega

end RamseyH1

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro G _ hMp hMin hCube
  have h4_17 : ¬ G.Adj 4 17 := by
    have h := (hCube (57, false) List.mem_cons_self).2
    change decide (G.Adj 4 17) = false at h
    exact of_decide_eq_false h
  have h3_17 : ¬ G.Adj 3 17 := by
    have hle := hMin RamseyH1.tau1 RamseyH1.tau1_ok
    exact RamseyH1.not_adj_of_prefix G RamseyH1.tau1 3 17
      [(10,17), (11,17), (12,17), (13,17), (14,17), (15,17), (16,17), (2,17)]
      _ (by decide) hle h4_17
  have h2_17 : ¬ G.Adj 2 17 := by
    have hle := hMin RamseyH1.tau2 RamseyH1.tau2_ok
    exact RamseyH1.not_adj_of_prefix G RamseyH1.tau2 2 17
      [(10,17), (11,17), (12,17), (13,17), (14,17), (15,17), (16,17)]
      _ (by decide) hle h4_17
  have hI5 := hMp.2.1
  have hnot0M := hMp.2.2.2.2.2.1
  have hnot0B := hMp.2.2.2.2.2.2.2.2.2.2.2.1
  have hpinM := hMp.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h0_2 : ¬ G.Adj 0 2 := hnot0M 2 (by decide) (by decide)
  have h0_3 : ¬ G.Adj 0 3 := hnot0M 3 (by decide) (by decide)
  have h0_4 : ¬ G.Adj 0 4 := hnot0M 4 (by decide) (by decide)
  have h0_17 : ¬ G.Adj 0 17 := hnot0B ⟨0, by decide⟩
  have h2_3 : ¬ G.Adj 2 3 := by
    have h := hpinM ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    intro hadj; exact absurd (h.mp hadj) (by decide)
  have h2_4 : ¬ G.Adj 2 4 := by
    have h := hpinM ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
    intro hadj; exact absurd (h.mp hadj) (by decide)
  have h3_4 : ¬ G.Adj 3 4 := by
    have h := hpinM ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
    intro hadj; exact absurd (h.mp hadj) (by decide)
  refine hI5 ({0, 2, 3, 4, 17} : Finset (Fin 24)) ⟨?_, by decide⟩
  intro x hx y hy hxy
  rw [SimpleGraph.compl_adj]
  refine ⟨hxy, ?_⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hxy
    | exact h0_2 | exact fun h => h0_2 ((G.adj_comm _ _).mp h)
    | exact h0_3 | exact fun h => h0_3 ((G.adj_comm _ _).mp h)
    | exact h0_4 | exact fun h => h0_4 ((G.adj_comm _ _).mp h)
    | exact h0_17 | exact fun h => h0_17 ((G.adj_comm _ _).mp h)
    | exact h2_3 | exact fun h => h2_3 ((G.adj_comm _ _).mp h)
    | exact h2_4 | exact fun h => h2_4 ((G.adj_comm _ _).mp h)
    | exact h3_4 | exact fun h => h3_4 ((G.adj_comm _ _).mp h)
    | exact h2_17 | exact fun h => h2_17 ((G.adj_comm _ _).mp h)
    | exact h3_17 | exact fun h => h3_17 ((G.adj_comm _ _).mp h)
    | exact h4_17 | exact fun h => h4_17 ((G.adj_comm _ _).mp h)
