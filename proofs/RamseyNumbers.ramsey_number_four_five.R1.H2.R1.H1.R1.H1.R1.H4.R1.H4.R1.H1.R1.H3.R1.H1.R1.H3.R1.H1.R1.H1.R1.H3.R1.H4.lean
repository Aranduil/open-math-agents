import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-
Proof of H4 for CaseMin 746529 486176 [(57, true), (29, false), (30, true), (71, true), (43, true), (85, false)].
The cube gives G.Adj 3 17, G.Adj 4 17, G.Adj 5 17, and not G.Adj 6 17.
Automorphism tau1 = [0,2,1,4,3,6,5,7] on M8 swaps 3 <-> 4, 5 <-> 6, 7 <-> 8 and fixes 2 and 10..23.
Thus 1 and tau1 agree on the first 10 entries of fesLit ((10..16,17), (2,17), (3,17), (4,17)),
while at (5,17) identity has edge (5,17) and tau1 has non-edge (6,17), contradicting lex-min.
-/

-- Step: RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.H3.R1.H4
-- Credit: @CainMinami

namespace RamseyH4

open Finset SimpleGraph

private def edgeBitC (w i j : Nat) : Bool :=
  (i != j) && w.testBit (max i j * (max i j - 1) / 2 + min i j)

private def vtx (n : Nat) : Fin 24 := ⟨n % 24, Nat.mod_lt _ (by decide)⟩

private def mkPerm (f g : Fin 24 → Fin 24) (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) :
    Equiv.Perm (Fin 24) :=
  ⟨f, g, hgf, hfg⟩

-- Automorphism tau1 of M8: [0,2,1,4,3,6,5,7] on {2..9}, swapping 3 <-> 4, 5 <-> 6, 7 <-> 8
private def f1 (x : Fin 24) : Fin 24 :=
  match x.val with
  | 3 => 4 | 4 => 3
  | 5 => 6 | 6 => 5
  | 7 => 8 | 8 => 7
  | _ => x

private def tau1 : Equiv.Perm (Fin 24) :=
  mkPerm f1 f1 (by decide) (by decide)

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
    (∀ i j : Fin 7, edgeBitC 746529 i.val j.val =
      edgeBitC 746529 ((tau1 ⟨(10 + i.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 10)
        ((tau1 ⟨(10 + j.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 10)) ∧
    (∀ i j : Fin 7, edgeBitC 486176 i.val j.val =
      edgeBitC 486176 ((tau1 ⟨(17 + i.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 17)
        ((tau1 ⟨(17 + j.val) % 24, Nat.mod_lt _ (by decide)⟩).val - 17)) := by
  decide

private lemma contra_tau1 (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (pref rest : List (Nat × Nat))
    (hpref : ∀ pr ∈ pref, (1 : Equiv.Perm (Fin 24)) (vtx pr.1) = tau1 (vtx pr.1) ∧
                          (1 : Equiv.Perm (Fin 24)) (vtx pr.2) = tau1 (vtx pr.2))
    (hle : (pref ++ (3, 17) :: (4, 17) :: (5, 17) :: rest).foldl
            (fun a pr => 2 * a + if G.Adj ((1 : Equiv.Perm (Fin 24)) (vtx pr.1)) ((1 : Equiv.Perm (Fin 24)) (vtx pr.2)) then 1 else 0) 0 ≤
           (pref ++ (3, 17) :: (4, 17) :: (5, 17) :: rest).foldl
            (fun a pr => 2 * a + if G.Adj (tau1 (vtx pr.1)) (tau1 (vtx pr.2)) then 1 else 0) 0)
    (h3 : G.Adj 3 17) (h4 : G.Adj 4 17) (h5 : G.Adj 5 17) (h6 : ¬ G.Adj 6 17) : False := by
  rw [List.foldl_append, List.foldl_append] at hle
  have heq := foldl_eq_of_eq G 1 tau1 pref 0 hpref
  set a := pref.foldl (fun a pr => 2 * a + if G.Adj ((1 : Equiv.Perm (Fin 24)) (vtx pr.1)) ((1 : Equiv.Perm (Fin 24)) (vtx pr.2)) then 1 else 0) 0
  rw [← heq] at hle
  simp only [List.foldl_cons] at hle
  have e3 : G.Adj ((1 : Equiv.Perm (Fin 24)) (vtx 3)) ((1 : Equiv.Perm (Fin 24)) (vtx 17)) ↔ G.Adj 3 17 := Iff.rfl
  have e4 : G.Adj ((1 : Equiv.Perm (Fin 24)) (vtx 4)) ((1 : Equiv.Perm (Fin 24)) (vtx 17)) ↔ G.Adj 4 17 := Iff.rfl
  have e5 : G.Adj ((1 : Equiv.Perm (Fin 24)) (vtx 5)) ((1 : Equiv.Perm (Fin 24)) (vtx 17)) ↔ G.Adj 5 17 := Iff.rfl
  have t3 : G.Adj (tau1 (vtx 3)) (tau1 (vtx 17)) ↔ G.Adj 4 17 := Iff.rfl
  have t4 : G.Adj (tau1 (vtx 4)) (tau1 (vtx 17)) ↔ G.Adj 3 17 := Iff.rfl
  have t5 : G.Adj (tau1 (vtx 5)) (tau1 (vtx 17)) ↔ G.Adj 6 17 := Iff.rfl
  rw [if_pos (e3.mpr h3), if_pos (e4.mpr h4), if_pos (e5.mpr h5),
      if_pos (t3.mpr h4), if_pos (t4.mpr h3), if_neg (mt t5.mp h6)] at hle
  have hlt := foldl_strict_mono G tau1 1 rest
    (a1 := 2 * (2 * (2 * a + 1) + 1) + 0)
    (a2 := 2 * (2 * (2 * a + 1) + 1) + 1) (by omega)
  omega

end RamseyH4

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro G _ _hMp hMin hCube
  have h3_17 : G.Adj 3 17 := by
    have h := (hCube (43, true) (by simp)).2
    change decide (G.Adj 3 17) = true at h
    exact of_decide_eq_true h
  have h4_17 : G.Adj 4 17 := by
    have h := (hCube (57, true) (by simp)).2
    change decide (G.Adj 4 17) = true at h
    exact of_decide_eq_true h
  have h5_17 : G.Adj 5 17 := by
    have h := (hCube (71, true) (by simp)).2
    change decide (G.Adj 5 17) = true at h
    exact of_decide_eq_true h
  have h6_17 : ¬ G.Adj 6 17 := by
    have h := (hCube (85, false) (by simp)).2
    change decide (G.Adj 6 17) = false at h
    exact of_decide_eq_false h
  exact RamseyH4.contra_tau1 G
    [(10,17), (11,17), (12,17), (13,17), (14,17), (15,17), (16,17), (2,17)]
    _ (by decide) (hMin RamseyH4.tau1 RamseyH4.tau1_ok) h3_17 h4_17 h5_17 h6_17
