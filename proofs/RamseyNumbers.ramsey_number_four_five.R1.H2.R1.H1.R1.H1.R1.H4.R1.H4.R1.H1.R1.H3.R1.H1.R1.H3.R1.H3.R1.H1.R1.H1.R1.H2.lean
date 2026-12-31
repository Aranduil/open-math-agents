import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1

-- Step: RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H1.R1.H3.R1.H3.R1.H1.R1.H1.R1.H2
-- Credit: @CainMinami

/-
# Structural proof of Ramsey(4,5) reduction leaf H2

Eliminates CaseMin 666115 486176 [(57, true), (148, false)] using two involutive
automorphisms of block A (C_7) and the fact that vertex 17 has degree 0 inside block B.
-/

namespace RamseyCaseMinH2

open Finset SimpleGraph

private def fesTail2 : List (Nat × Nat) := [(12,17), (13,17), (14,17), (15,17), (16,17), (2,17), (3,17), (4,17), (5,17), (6,17), (7,17), (8,17), (9,17), (1,17), (10,18), (11,18), (12,18), (13,18), (14,18), (15,18), (16,18), (2,18), (3,18), (4,18), (5,18), (6,18), (7,18), (8,18), (9,18), (1,18), (10,19), (11,19), (12,19), (13,19), (14,19), (15,19), (16,19), (2,19), (3,19), (4,19), (5,19), (6,19), (7,19), (8,19), (9,19), (1,19), (10,20), (11,20), (12,20), (13,20), (14,20), (15,20), (16,20), (2,20), (3,20), (4,20), (5,20), (6,20), (7,20), (8,20), (9,20), (1,20), (10,21), (11,21), (12,21), (13,21), (14,21), (15,21), (16,21), (2,21), (3,21), (4,21), (5,21), (6,21), (7,21), (8,21), (9,21), (1,21), (10,22), (11,22), (12,22), (13,22), (14,22), (15,22), (16,22), (2,22), (3,22), (4,22), (5,22), (6,22), (7,22), (8,22), (9,22), (1,22), (10,23), (11,23), (12,23), (13,23), (14,23), (15,23), (16,23), (2,23), (3,23), (4,23), (5,23), (6,23), (7,23), (8,23), (9,23), (1,23), (2,10), (3,10), (4,10), (5,10), (6,10), (7,10), (8,10), (9,10), (1,10), (2,11), (3,11), (4,11), (5,11), (6,11), (7,11), (8,11), (9,11), (1,11), (2,12), (3,12), (4,12), (5,12), (6,12), (7,12), (8,12), (9,12), (1,12), (2,13), (3,13), (4,13), (5,13), (6,13), (7,13), (8,13), (9,13), (1,13), (2,14), (3,14), (4,14), (5,14), (6,14), (7,14), (8,14), (9,14), (1,14), (2,15), (3,15), (4,15), (5,15), (6,15), (7,15), (8,15), (9,15), (1,15), (2,16), (3,16), (4,16), (5,16), (6,16), (7,16), (8,16), (9,16), (1,16), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9)]

private lemma foldl_bit_lt {α : Type*} (f g : α → Prop) [DecidablePred f] [DecidablePred g] :
    ∀ (xs : List α) {a b : Nat}, a < b →
      xs.foldl (fun acc x => 2 * acc + if f x then 1 else 0) a <
      xs.foldl (fun acc x => 2 * acc + if g x then 1 else 0) b
  | [], _, _, h => h
  | _ :: xs, _, _, h => foldl_bit_lt f g xs (by dsimp only; split_ifs <;> omega)

private def permFun1 (x : Fin 24) : Fin 24 :=
  match x.val with
  | 10 => ⟨12, by decide⟩
  | 11 => ⟨16, by decide⟩
  | 12 => ⟨10, by decide⟩
  | 13 => ⟨13, by decide⟩
  | 14 => ⟨15, by decide⟩
  | 15 => ⟨14, by decide⟩
  | 16 => ⟨11, by decide⟩
  | _ => x

private def perm1 : Equiv.Perm (Fin 24) where
  toFun := permFun1
  invFun := permFun1
  left_inv := by decide
  right_inv := by decide

private def permFun2 (x : Fin 24) : Fin 24 :=
  match x.val with
  | 10 => ⟨10, by decide⟩
  | 11 => ⟨12, by decide⟩
  | 12 => ⟨11, by decide⟩
  | 13 => ⟨14, by decide⟩
  | 14 => ⟨13, by decide⟩
  | 15 => ⟨16, by decide⟩
  | 16 => ⟨15, by decide⟩
  | _ => x

private def perm2 : Equiv.Perm (Fin 24) where
  toFun := permFun2
  invFun := permFun2
  left_inv := by decide
  right_inv := by decide

private lemma bw_no_v17 : ∀ j : Fin 7, 0 < j.val → (486176 : Nat).testBit (j.val * (j.val - 1) / 2 + 0) = false := by
  decide

private lemma card_13_to_16 : (Finset.univ.filter (fun v : Fin 24 => 13 ≤ v.val ∧ v.val ≤ 16)).card = 4 := by
  decide

end RamseyCaseMinH2

open RamseyCaseMinH2 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro G _ hM hMin hCube
  rcases hM with ⟨_, _, _, _, _, _, _, hdegR, _, _, _, _, _, _, hpinB⟩
  have h148 := (hCube (148, false) (by simp)).2
  have hnot1217 : ¬ G.Adj ⟨12, by decide⟩ ⟨17, by decide⟩ := by
    change decide (G.Adj ⟨12, by decide⟩ ⟨17, by decide⟩) = false at h148
    exact of_decide_eq_false h148
  have hnot1017 : ¬ G.Adj ⟨10, by decide⟩ ⟨17, by decide⟩ := by
    intro hadj10
    have hle := hMin perm1 ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    change ((10, 17) :: (11, 17) :: fesTail2).foldl
      (fun acc pr => 2 * acc + if G.Adj ((1 : Equiv.Perm (Fin 24)) ⟨pr.1 % 24, Nat.mod_lt _ (by decide)⟩)
        ((1 : Equiv.Perm (Fin 24)) ⟨pr.2 % 24, Nat.mod_lt _ (by decide)⟩) then 1 else 0) 0 ≤
      ((10, 17) :: (11, 17) :: fesTail2).foldl
      (fun acc pr => 2 * acc + if G.Adj (perm1 ⟨pr.1 % 24, Nat.mod_lt _ (by decide)⟩)
        (perm1 ⟨pr.2 % 24, Nat.mod_lt _ (by decide)⟩) then 1 else 0) 0 at hle
    have hlt := foldl_bit_lt
      (fun pr : Nat × Nat => G.Adj (perm1 ⟨pr.1 % 24, Nat.mod_lt _ (by decide)⟩) (perm1 ⟨pr.2 % 24, Nat.mod_lt _ (by decide)⟩))
      (fun pr : Nat × Nat => G.Adj ((1 : Equiv.Perm (Fin 24)) ⟨pr.1 % 24, Nat.mod_lt _ (by decide)⟩) ((1 : Equiv.Perm (Fin 24)) ⟨pr.2 % 24, Nat.mod_lt _ (by decide)⟩))
      ((11, 17) :: fesTail2)
      (a := 2 * 0 + if G.Adj (perm1 ⟨10 % 24, Nat.mod_lt _ (by decide)⟩) (perm1 ⟨17 % 24, Nat.mod_lt _ (by decide)⟩) then 1 else 0)
      (b := 2 * 0 + if G.Adj ((1 : Equiv.Perm (Fin 24)) ⟨10 % 24, Nat.mod_lt _ (by decide)⟩) ((1 : Equiv.Perm (Fin 24)) ⟨17 % 24, Nat.mod_lt _ (by decide)⟩) then 1 else 0)
      (by
        have h1 : perm1 ⟨10 % 24, Nat.mod_lt _ (by decide)⟩ = ⟨12, by decide⟩ := by decide
        have h2 : perm1 ⟨17 % 24, Nat.mod_lt _ (by decide)⟩ = ⟨17, by decide⟩ := by decide
        have h3 : (1 : Equiv.Perm (Fin 24)) ⟨10 % 24, Nat.mod_lt _ (by decide)⟩ = ⟨10, by decide⟩ := by decide
        have h4 : (1 : Equiv.Perm (Fin 24)) ⟨17 % 24, Nat.mod_lt _ (by decide)⟩ = ⟨17, by decide⟩ := by decide
        rw [h1, h2, h3, h4, if_neg hnot1217, if_pos hadj10]
        omega)
    simp only [List.foldl_cons] at hle hlt
    omega
  have hnot1117 : ¬ G.Adj ⟨11, by decide⟩ ⟨17, by decide⟩ := by
    intro hadj11
    have hle := hMin perm2 ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    change ((10, 17) :: (11, 17) :: fesTail2).foldl
      (fun acc pr => 2 * acc + if G.Adj ((1 : Equiv.Perm (Fin 24)) ⟨pr.1 % 24, Nat.mod_lt _ (by decide)⟩)
        ((1 : Equiv.Perm (Fin 24)) ⟨pr.2 % 24, Nat.mod_lt _ (by decide)⟩) then 1 else 0) 0 ≤
      ((10, 17) :: (11, 17) :: fesTail2).foldl
      (fun acc pr => 2 * acc + if G.Adj (perm2 ⟨pr.1 % 24, Nat.mod_lt _ (by decide)⟩)
        (perm2 ⟨pr.2 % 24, Nat.mod_lt _ (by decide)⟩) then 1 else 0) 0 at hle
    simp only [List.foldl_cons] at hle
    have hlt := foldl_bit_lt
      (fun pr : Nat × Nat => G.Adj (perm2 ⟨pr.1 % 24, Nat.mod_lt _ (by decide)⟩) (perm2 ⟨pr.2 % 24, Nat.mod_lt _ (by decide)⟩))
      (fun pr : Nat × Nat => G.Adj ((1 : Equiv.Perm (Fin 24)) ⟨pr.1 % 24, Nat.mod_lt _ (by decide)⟩) ((1 : Equiv.Perm (Fin 24)) ⟨pr.2 % 24, Nat.mod_lt _ (by decide)⟩))
      fesTail2
      (a := 2 * (2 * 0 + if G.Adj (perm2 ⟨10 % 24, Nat.mod_lt _ (by decide)⟩) (perm2 ⟨17 % 24, Nat.mod_lt _ (by decide)⟩) then 1 else 0) +
        if G.Adj (perm2 ⟨11 % 24, Nat.mod_lt _ (by decide)⟩) (perm2 ⟨17 % 24, Nat.mod_lt _ (by decide)⟩) then 1 else 0)
      (b := 2 * (2 * 0 + if G.Adj ((1 : Equiv.Perm (Fin 24)) ⟨10 % 24, Nat.mod_lt _ (by decide)⟩) ((1 : Equiv.Perm (Fin 24)) ⟨17 % 24, Nat.mod_lt _ (by decide)⟩) then 1 else 0) +
        if G.Adj ((1 : Equiv.Perm (Fin 24)) ⟨11 % 24, Nat.mod_lt _ (by decide)⟩) ((1 : Equiv.Perm (Fin 24)) ⟨17 % 24, Nat.mod_lt _ (by decide)⟩) then 1 else 0)
      (by
        have h1 : perm2 ⟨10 % 24, Nat.mod_lt _ (by decide)⟩ = ⟨10, by decide⟩ := by decide
        have h2 : perm2 ⟨11 % 24, Nat.mod_lt _ (by decide)⟩ = ⟨12, by decide⟩ := by decide
        have h3 : perm2 ⟨17 % 24, Nat.mod_lt _ (by decide)⟩ = ⟨17, by decide⟩ := by decide
        have h4 : (1 : Equiv.Perm (Fin 24)) ⟨10 % 24, Nat.mod_lt _ (by decide)⟩ = ⟨10, by decide⟩ := by decide
        have h5 : (1 : Equiv.Perm (Fin 24)) ⟨11 % 24, Nat.mod_lt _ (by decide)⟩ = ⟨11, by decide⟩ := by decide
        have h6 : (1 : Equiv.Perm (Fin 24)) ⟨17 % 24, Nat.mod_lt _ (by decide)⟩ = ⟨17, by decide⟩ := by decide
        rw [h1, h2, h3, h4, h5, h6, if_neg hnot1017, if_neg hnot1217, if_pos hadj11]
        omega)
    omega
  have h5 : 5 ≤ ((Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)).filter (G.Adj ⟨17, by decide⟩)).card :=
    (hdegR ⟨17, by decide⟩ (by decide)).1
  have hsub : ((Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)).filter (G.Adj ⟨17, by decide⟩)) ⊆
      Finset.univ.filter (fun v : Fin 24 => 13 ≤ v.val ∧ v.val ≤ 16) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rcases hv with ⟨hv10, hadj⟩
    have hvne10 : v.val ≠ 10 := by
      intro heq
      have hv' : v = ⟨10, by decide⟩ := Fin.ext heq
      rw [hv'] at hadj
      exact hnot1017 hadj.symm
    have hvne11 : v.val ≠ 11 := by
      intro heq
      have hv' : v = ⟨11, by decide⟩ := Fin.ext heq
      rw [hv'] at hadj
      exact hnot1117 hadj.symm
    have hvne12 : v.val ≠ 12 := by
      intro heq
      have hv' : v = ⟨12, by decide⟩ := Fin.ext heq
      rw [hv'] at hadj
      exact hnot1217 hadj.symm
    have hvlt17 : v.val < 17 := by
      by_contra hlt
      have hge : 17 ≤ v.val := Nat.le_of_not_lt hlt
      by_cases heq17 : v.val = 17
      · have hv' : v = ⟨17, by decide⟩ := Fin.ext heq17
        rw [hv'] at hadj
        exact G.ne_of_adj hadj rfl
      · let i : Fin 7 := ⟨0, by decide⟩
        let j : Fin 7 := ⟨v.val - 17, by omega⟩
        have hij : i < j := by
          change 0 < v.val - 17
          omega
        have hpin := hpinB i j hij
        have hv1 : (⟨17 + i.val, by omega⟩ : Fin 24) = ⟨17, by decide⟩ := Fin.ext (by simp [i])
        have hv2 : (⟨17 + j.val, by omega⟩ : Fin 24) = v := Fin.ext (by simp [j]; omega)
        rw [hv1, hv2] at hpin
        have hbit := hpin.mp hadj
        have hfalse := bw_no_v17 j (by change 0 < v.val - 17; omega)
        rw [hfalse] at hbit
        exact Bool.noConfusion hbit
    omega
  have hle4 : ((Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)).filter (G.Adj ⟨17, by decide⟩)).card ≤ 4 := by
    calc ((Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)).filter (G.Adj ⟨17, by decide⟩)).card
        ≤ (Finset.univ.filter (fun v : Fin 24 => 13 ≤ v.val ∧ v.val ≤ 16)).card := Finset.card_le_card hsub
      _ = 4 := card_13_to_16
  omega
