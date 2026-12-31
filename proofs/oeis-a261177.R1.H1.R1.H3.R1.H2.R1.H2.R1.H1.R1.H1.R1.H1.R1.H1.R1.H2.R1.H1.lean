import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! Reduction oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1: pins g 43=(2,0), g 21=(4,6), g 27=(5,6), splits g 9=(5,1) vs (4,0). -/

open scoped BigOperators
open Finset

namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

private def X (s : Fin 49) : ℤ := 2 * ((s.val / 7 : ℕ) : ℤ) - 6
private def Y (s : Fin 49) : ℤ := 2 * ((s.val % 7 : ℕ) : ℤ) - 6
private def R (s : Fin 49) : ℤ := (X s) ^ 2 + (Y s) ^ 2
private def xIdx (s : Fin 49) : Fin 7 := ⟨s.val / 7, by omega⟩
private def yIdx (s : Fin 49) : Fin 7 := ⟨s.val % 7, by omega⟩

private lemma xIdx_coord (s : Fin 49) : 2 * ((xIdx s).val : ℤ) - 6 = X s := rfl
private lemma yIdx_coord (s : Fin 49) : 2 * ((yIdx s).val : ℤ) - 6 = Y s := rfl

private def f7 (a0 a1 a2 a3 a4 a5 a6 : ℤ) (xi : Fin 7) : ℤ := match xi.val with
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | _ => a6

private def f49 (r0 r1 r2 r3 r4 r5 r6 : Fin 7 → ℤ) (s : Fin 49) : ℤ :=
  match s.val / 7 with
  | 0 => r0 (yIdx s) | 1 => r1 (yIdx s) | 2 => r2 (yIdx s) | 3 => r3 (yIdx s)
  | 4 => r4 (yIdx s) | 5 => r5 (yIdx s) | _ => r6 (yIdx s)

private def W (i : Fin 49) : ℤ := match i.val with
  | 0 => 49 | 1 => 73 | 2 => 81 | 3 => 97 | 4 => 85 | 5 => 121 | 6 => 91 | 7 => 121 | 8 => 111 | 9 => 125 | 10 => 89 | 11 => 161 | 12 => 85 | 13 => 133 | 14 => 141 | 15 => 145 | 16 => 81 | 17 => 163 | 18 => 85 | 19 => 165 | 20 => 147 | 21 => 133 | 22 => 93 | 23 => 201 | 24 => 85 | 25 => 109 | 26 => 111 | 27 => 157 | 28 => 49 | 29 => 197 | 30 => 49 | 31 => 145 | 32 => 121 | 33 => 105 | 34 => 127 | 35 => 203 | 36 => 49 | 37 => 109 | 38 => 117 | 39 => 189 | 40 => 49 | 41 => 205 | 42 => 49 | 43 => 157 | 44 => 171 | 45 => 117 | 46 => 49 | 47 => 225
  | _ => 91

private def phiFast (d : ℕ) : ℤ := match d with
  | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 4 | 6 => 2 | 7 => 6 | 8 => 4
  | 9 => 6 | 10 => 4 | 11 => 10 | 12 => 4 | 13 => 12 | 14 => 6 | 15 => 8 | 16 => 8
  | 17 => 16 | 18 => 6 | 19 => 18 | 20 => 8 | 21 => 12 | 22 => 10 | 23 => 22 | 24 => 8
  | _ => 0

private lemma phiFast_eq : ∀ d ∈ Icc 1 24, phiFast d = (d.totient : ℤ) := by decide +kernel

private def Sx (q : Equiv.Perm (Fin 49)) (d : ℕ) : ℤ :=
  ∑ i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1), X (q i)

private def Sy (q : Equiv.Perm (Fin 49)) (d : ℕ) : ℤ :=
  ∑ i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1), Y (q i)

private def obj (q : Equiv.Perm (Fin 49)) : ℤ :=
  (∑ i : Fin 49, W i * R (q i)) - ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2)

private lemma W_eq (i : Fin 49) :
    (∑ d ∈ Icc 1 24, if i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1) then
      (d.totient : ℤ) * ((univ.filter (fun j : Fin 49 => d ∣ j.val + 1)).card : ℤ) else 0) = W i := by
  revert i; decide +kernel

set_option maxRecDepth 4000 in
private lemma sum_fin49 (f : Fin 49 → ℤ) : (∑ i : Fin 49, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 := by
  have hu : (univ : Finset (Fin 49)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48} := by decide
  rw [hu]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel

private lemma sum_Icc24_phi (q : Equiv.Perm (Fin 49)) :
    (∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2)) = 1 * (Sx q 1 ^ 2 + Sy q 1 ^ 2) + 1 * (Sx q 2 ^ 2 + Sy q 2 ^ 2) + 2 * (Sx q 3 ^ 2 + Sy q 3 ^ 2) + 2 * (Sx q 4 ^ 2 + Sy q 4 ^ 2) + 4 * (Sx q 5 ^ 2 + Sy q 5 ^ 2) + 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 6 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) + 4 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 6 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 10 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) + 12 * (Sx q 13 ^ 2 + Sy q 13 ^ 2) + 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 8 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) + 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 10 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) := by
  have hu : Icc 1 24 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24} := by decide
  rw [hu]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel

private lemma sum_perm_eq (q : Equiv.Perm (Fin 49)) (V : Fin 49 → ℤ) :
    (∑ i : Fin 49, V (q i)) = ∑ s : Fin 49, V s :=
  Equiv.sum_comp q V

private lemma obj_eq_grid (g : Fin 49 → Fin 7 × Fin 7) (q : Equiv.Perm (Fin 49))
    (hq : ∀ i, (q i).val = 7 * (g i).1.val + (g i).2.val) :
    (∑ d ∈ Icc 1 (49 / 2),
      let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
      (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)) ^ 2 +
        (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)) ^ 2)) -
        (∑ i ∈ s, (2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1))) ^ 2 -
        (∑ i ∈ s, (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1))) ^ 2)) = obj q := by
  have hx : ∀ i : Fin 49, (2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)) = X (q i) := by
    intro i; unfold X; have h1 := hq i; have h2 := (g i).2.isLt
    have hdiv : (q i).val / 7 = (g i).1.val := by omega
    rw [hdiv]; ring
  have hy : ∀ i : Fin 49, (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)) = Y (q i) := by
    intro i; unfold Y; have h1 := hq i; have h2 := (g i).2.isLt
    have hmod : (q i).val % 7 = (g i).2.val := by omega
    rw [hmod]; ring
  have h1 : ∀ d ∈ Icc 1 24,
      (d.totient : ℤ) * (((univ.filter (fun i : Fin 49 => d ∣ i.val + 1)).card : ℤ) *
        (∑ i ∈ univ.filter (fun i : Fin 49 => d ∣ i.val + 1),
          ((2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)) ^ 2 + (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)) ^ 2)) -
        (∑ i ∈ univ.filter (fun i : Fin 49 => d ∣ i.val + 1), (2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1))) ^ 2 -
        (∑ i ∈ univ.filter (fun i : Fin 49 => d ∣ i.val + 1), (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1))) ^ 2) =
      (∑ i : Fin 49, (if i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1) then
        (d.totient : ℤ) * ((univ.filter (fun j : Fin 49 => d ∣ j.val + 1)).card : ℤ) else 0) * R (q i)) -
      phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    intro d hd
    simp only [hx, hy]
    rw [phiFast_eq d hd]
    unfold Sx Sy R
    have hsum : (∑ i : Fin 49, (if i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1) then
        (d.totient : ℤ) * ((univ.filter (fun j : Fin 49 => d ∣ j.val + 1)).card : ℤ) else 0) *
        (X (q i) ^ 2 + Y (q i) ^ 2)) =
      (d.totient : ℤ) * ((univ.filter (fun j : Fin 49 => d ∣ j.val + 1)).card : ℤ) *
        (∑ i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1), (X (q i) ^ 2 + Y (q i) ^ 2)) := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    rw [hsum]; ring
  change (∑ d ∈ Icc 1 24, _) = obj q
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
  unfold obj
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, W_eq i]

private def stepVal (M : Fin 7 → ℤ) (xi : Fin 7) (pen : ℤ → ℤ) (s : ℤ) : ℤ :=
  M xi - pen s

private def chainVal (x : Fin 49 → Fin 7) : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) → ℤ → ℤ
  | [], _ => 0
  | (i, M, fd, pen) :: rest, s =>
    let s' := s + fd + (2 * ((x i).val : ℤ) - 6)
    stepVal M (x i) pen s' + chainVal x rest s'

private def max7 (a0 a1 a2 a3 a4 a5 a6 : ℤ) : ℤ :=
  max a0 (max a1 (max a2 (max a3 (max a4 (max a5 a6)))))

private lemma le_max7 (x a0 a1 a2 a3 a4 a5 a6 : ℤ) (xi : Fin 7)
    (h : x ≤ match xi.val with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | _ => a6) :
    x ≤ max7 a0 a1 a2 a3 a4 a5 a6 := by
  unfold max7
  fin_cases xi <;> simp at h <;> omega

private def getL (l : List ℤ) (k : ℕ) : ℤ := l.getD k 0

private def stepCell (M : Fin 7 → ℤ) (pen : ℤ → ℤ) (nxt : List ℤ) (s' : ℤ) (off : ℤ) : ℤ :=
  let v (xi : Fin 7) := M xi - pen (s' + (2 * (xi.val : ℤ) - 6)) + getL nxt ((s' + (2 * (xi.val : ℤ) - 6) - off) / 2).toNat
  max7 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)

private def stepList (M : Fin 7 → ℤ) (fd : ℤ) (pen : ℤ → ℤ) (nxt : List ℤ) (off lo : ℤ) : ℕ → List ℤ
  | 0 => []
  | n + 1 => stepCell M pen nxt (lo + fd) off :: stepList M fd pen nxt off (lo + 2) n

private lemma getL_stepList (M : Fin 7 → ℤ) (fd : ℤ) (pen : ℤ → ℤ) (nxt : List ℤ) (off lo : ℤ) :
    ∀ n k, k < n → getL (stepList M fd pen nxt off lo n) k = stepCell M pen nxt (lo + 2 * (k : ℤ) + fd) off
  | 0, _, hk => by omega
  | n + 1, 0, _ => by simp [stepList, getL]
  | n + 1, k + 1, hk => by
    simp only [stepList, getL, List.getD_cons_succ]
    have ih := getL_stepList M fd pen nxt off (lo + 2) n k (by omega)
    unfold getL at ih; rw [ih]; congr 1; push_cast; ring

private def dpList : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) → ℤ → ℕ → List ℤ
  | [], _, cnt => List.replicate cnt 0
  | (_, M, fd, pen) :: rest, lo, cnt =>
    let off' := lo + fd - 6
    let nxt := dpList rest off' (cnt + 6)
    stepList M fd pen nxt off' lo cnt

private lemma dpList_bound (x : Fin 49 → Fin 7) :
    ∀ (steps : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ))) (lo : ℤ) (cnt : ℕ) (k : ℕ),
      k < cnt → chainVal x steps (lo + 2 * (k : ℤ)) ≤ getL (dpList steps lo cnt) k
  | [], lo, cnt, k, hk => by
    simp [chainVal, dpList, getL, List.getD_eq_getElem?_getD, hk]
  | (i, M, fd, pen) :: rest, lo, cnt, k, hk => by
    unfold dpList chainVal stepVal
    rw [getL_stepList M fd pen _ (lo + fd - 6) lo cnt k hk]
    set s' := lo + 2 * (k : ℤ) + fd + (2 * ((x i).val : ℤ) - 6)
    have hk' : k + (x i).val < cnt + 6 := by have := (x i).isLt; omega
    have hs' : lo + fd - 6 + 2 * ((k + (x i).val : ℕ) : ℤ) = s' := by push_cast; ring
    have ih := dpList_bound x rest (lo + fd - 6) (cnt + 6) (k + (x i).val) hk'
    rw [hs'] at ih
    have hidx : ((lo + 2 * (k : ℤ) + fd + (2 * ((x i).val : ℤ) - 6) - (lo + fd - 6)) / 2).toNat = k + (x i).val := by omega
    unfold stepCell
    refine le_max7 _ _ _ _ _ _ _ _ (x i) ?_
    have hstep : M (x i) - pen s' + chainVal x rest s' ≤
        M (x i) - pen s' + getL (dpList rest (lo + fd - 6) (cnt + 6)) (k + (x i).val) := by linarith
    have hxi : ∀ (c : Fin 7), x i = c →
        M (x i) - pen s' + chainVal x rest s' ≤
        M c - pen (lo + 2 * (k : ℤ) + fd + (2 * (c.val : ℤ) - 6)) +
          getL (dpList rest (lo + fd - 6) (cnt + 6))
            ((lo + 2 * (k : ℤ) + fd + (2 * (c.val : ℤ) - 6) - (lo + fd - 6)) / 2).toNat := by
      intro c hc; rw [← hc, hidx]; exact hstep
    have hcases : x i = 0 ∨ x i = 1 ∨ x i = 2 ∨ x i = 3 ∨ x i = 4 ∨ x i = 5 ∨ x i = 6 := by
      generalize x i = v; fin_cases v <;> simp
    rcases hcases with h | h | h | h | h | h | h <;> (have hr := hxi _ h; rw [h] at hr ⊢; exact hr)

private lemma chainVal_zero_le_dpList (x : Fin 49 → Fin 7)
    (steps : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ))) (B : ℤ)
    (hok : getL (dpList steps 0 1) 0 ≤ B) :
    chainVal x steps 0 ≤ B := by
  have h := dpList_bound x steps 0 1 0 (by omega)
  simp only [Nat.cast_zero, mul_zero, add_zero] at h
  exact le_trans h hok

private lemma labels_2 : univ.filter (fun j : Fin 49 => 2 ∣ j.val + 1) = {1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47} := by decide +kernel
private lemma Sx_2 (q : Equiv.Perm (Fin 49)) : Sx q 2 = X (q 1) + X (q 3) + X (q 5) + X (q 7) + X (q 9) + X (q 11) + X (q 13) + X (q 15) + X (q 17) + X (q 19) + X (q 21) + X (q 23) + X (q 25) + X (q 27) + X (q 29) + X (q 31) + X (q 33) + X (q 35) + X (q 37) + X (q 39) + X (q 41) + X (q 43) + X (q 45) + X (q 47) := by
  unfold Sx; rw [labels_2]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_2 (q : Equiv.Perm (Fin 49)) : Sy q 2 = Y (q 1) + Y (q 3) + Y (q 5) + Y (q 7) + Y (q 9) + Y (q 11) + Y (q 13) + Y (q 15) + Y (q 17) + Y (q 19) + Y (q 21) + Y (q 23) + Y (q 25) + Y (q 27) + Y (q 29) + Y (q 31) + Y (q 33) + Y (q 35) + Y (q 37) + Y (q 39) + Y (q 41) + Y (q 43) + Y (q 45) + Y (q 47) := by
  unfold Sy; rw [labels_2]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_3 : univ.filter (fun j : Fin 49 => 3 ∣ j.val + 1) = {2, 5, 8, 11, 14, 17, 20, 23, 26, 29, 32, 35, 38, 41, 44, 47} := by decide +kernel
private lemma Sx_3 (q : Equiv.Perm (Fin 49)) : Sx q 3 = X (q 2) + X (q 5) + X (q 8) + X (q 11) + X (q 14) + X (q 17) + X (q 20) + X (q 23) + X (q 26) + X (q 29) + X (q 32) + X (q 35) + X (q 38) + X (q 41) + X (q 44) + X (q 47) := by
  unfold Sx; rw [labels_3]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_3 (q : Equiv.Perm (Fin 49)) : Sy q 3 = Y (q 2) + Y (q 5) + Y (q 8) + Y (q 11) + Y (q 14) + Y (q 17) + Y (q 20) + Y (q 23) + Y (q 26) + Y (q 29) + Y (q 32) + Y (q 35) + Y (q 38) + Y (q 41) + Y (q 44) + Y (q 47) := by
  unfold Sy; rw [labels_3]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_4 : univ.filter (fun j : Fin 49 => 4 ∣ j.val + 1) = {3, 7, 11, 15, 19, 23, 27, 31, 35, 39, 43, 47} := by decide +kernel
private lemma Sx_4 (q : Equiv.Perm (Fin 49)) : Sx q 4 = X (q 3) + X (q 7) + X (q 11) + X (q 15) + X (q 19) + X (q 23) + X (q 27) + X (q 31) + X (q 35) + X (q 39) + X (q 43) + X (q 47) := by
  unfold Sx; rw [labels_4]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_4 (q : Equiv.Perm (Fin 49)) : Sy q 4 = Y (q 3) + Y (q 7) + Y (q 11) + Y (q 15) + Y (q 19) + Y (q 23) + Y (q 27) + Y (q 31) + Y (q 35) + Y (q 39) + Y (q 43) + Y (q 47) := by
  unfold Sy; rw [labels_4]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_5 : univ.filter (fun j : Fin 49 => 5 ∣ j.val + 1) = {4, 9, 14, 19, 24, 29, 34, 39, 44} := by decide +kernel
private lemma Sx_5 (q : Equiv.Perm (Fin 49)) : Sx q 5 = X (q 4) + X (q 9) + X (q 14) + X (q 19) + X (q 24) + X (q 29) + X (q 34) + X (q 39) + X (q 44) := by
  unfold Sx; rw [labels_5]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_5 (q : Equiv.Perm (Fin 49)) : Sy q 5 = Y (q 4) + Y (q 9) + Y (q 14) + Y (q 19) + Y (q 24) + Y (q 29) + Y (q 34) + Y (q 39) + Y (q 44) := by
  unfold Sy; rw [labels_5]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_6 : univ.filter (fun j : Fin 49 => 6 ∣ j.val + 1) = {5, 11, 17, 23, 29, 35, 41, 47} := by decide +kernel
private lemma Sx_6 (q : Equiv.Perm (Fin 49)) : Sx q 6 = X (q 5) + X (q 11) + X (q 17) + X (q 23) + X (q 29) + X (q 35) + X (q 41) + X (q 47) := by
  unfold Sx; rw [labels_6]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_6 (q : Equiv.Perm (Fin 49)) : Sy q 6 = Y (q 5) + Y (q 11) + Y (q 17) + Y (q 23) + Y (q 29) + Y (q 35) + Y (q 41) + Y (q 47) := by
  unfold Sy; rw [labels_6]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_7 : univ.filter (fun j : Fin 49 => 7 ∣ j.val + 1) = {6, 13, 20, 27, 34, 41, 48} := by decide +kernel
private lemma Sx_7 (q : Equiv.Perm (Fin 49)) : Sx q 7 = X (q 6) + X (q 13) + X (q 20) + X (q 27) + X (q 34) + X (q 41) + X (q 48) := by
  unfold Sx; rw [labels_7]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_7 (q : Equiv.Perm (Fin 49)) : Sy q 7 = Y (q 6) + Y (q 13) + Y (q 20) + Y (q 27) + Y (q 34) + Y (q 41) + Y (q 48) := by
  unfold Sy; rw [labels_7]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_8 : univ.filter (fun j : Fin 49 => 8 ∣ j.val + 1) = {7, 15, 23, 31, 39, 47} := by decide +kernel
private lemma Sx_8 (q : Equiv.Perm (Fin 49)) : Sx q 8 = X (q 7) + X (q 15) + X (q 23) + X (q 31) + X (q 39) + X (q 47) := by
  unfold Sx; rw [labels_8]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_8 (q : Equiv.Perm (Fin 49)) : Sy q 8 = Y (q 7) + Y (q 15) + Y (q 23) + Y (q 31) + Y (q 39) + Y (q 47) := by
  unfold Sy; rw [labels_8]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_9 : univ.filter (fun j : Fin 49 => 9 ∣ j.val + 1) = {8, 17, 26, 35, 44} := by decide +kernel
private lemma Sx_9 (q : Equiv.Perm (Fin 49)) : Sx q 9 = X (q 8) + X (q 17) + X (q 26) + X (q 35) + X (q 44) := by
  unfold Sx; rw [labels_9]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_9 (q : Equiv.Perm (Fin 49)) : Sy q 9 = Y (q 8) + Y (q 17) + Y (q 26) + Y (q 35) + Y (q 44) := by
  unfold Sy; rw [labels_9]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_10 : univ.filter (fun j : Fin 49 => 10 ∣ j.val + 1) = {9, 19, 29, 39} := by decide +kernel
private lemma Sx_10 (q : Equiv.Perm (Fin 49)) : Sx q 10 = X (q 9) + X (q 19) + X (q 29) + X (q 39) := by
  unfold Sx; rw [labels_10]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_10 (q : Equiv.Perm (Fin 49)) : Sy q 10 = Y (q 9) + Y (q 19) + Y (q 29) + Y (q 39) := by
  unfold Sy; rw [labels_10]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_11 : univ.filter (fun j : Fin 49 => 11 ∣ j.val + 1) = {10, 21, 32, 43} := by decide +kernel
private lemma Sx_11 (q : Equiv.Perm (Fin 49)) : Sx q 11 = X (q 10) + X (q 21) + X (q 32) + X (q 43) := by
  unfold Sx; rw [labels_11]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_11 (q : Equiv.Perm (Fin 49)) : Sy q 11 = Y (q 10) + Y (q 21) + Y (q 32) + Y (q 43) := by
  unfold Sy; rw [labels_11]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_12 : univ.filter (fun j : Fin 49 => 12 ∣ j.val + 1) = {11, 23, 35, 47} := by decide +kernel
private lemma Sx_12 (q : Equiv.Perm (Fin 49)) : Sx q 12 = X (q 11) + X (q 23) + X (q 35) + X (q 47) := by
  unfold Sx; rw [labels_12]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_12 (q : Equiv.Perm (Fin 49)) : Sy q 12 = Y (q 11) + Y (q 23) + Y (q 35) + Y (q 47) := by
  unfold Sy; rw [labels_12]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_13 : univ.filter (fun j : Fin 49 => 13 ∣ j.val + 1) = {12, 25, 38} := by decide +kernel
private lemma Sx_13 (q : Equiv.Perm (Fin 49)) : Sx q 13 = X (q 12) + X (q 25) + X (q 38) := by
  unfold Sx; rw [labels_13]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_13 (q : Equiv.Perm (Fin 49)) : Sy q 13 = Y (q 12) + Y (q 25) + Y (q 38) := by
  unfold Sy; rw [labels_13]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_14 : univ.filter (fun j : Fin 49 => 14 ∣ j.val + 1) = {13, 27, 41} := by decide +kernel
private lemma Sx_14 (q : Equiv.Perm (Fin 49)) : Sx q 14 = X (q 13) + X (q 27) + X (q 41) := by
  unfold Sx; rw [labels_14]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_14 (q : Equiv.Perm (Fin 49)) : Sy q 14 = Y (q 13) + Y (q 27) + Y (q 41) := by
  unfold Sy; rw [labels_14]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_15 : univ.filter (fun j : Fin 49 => 15 ∣ j.val + 1) = {14, 29, 44} := by decide +kernel
private lemma Sx_15 (q : Equiv.Perm (Fin 49)) : Sx q 15 = X (q 14) + X (q 29) + X (q 44) := by
  unfold Sx; rw [labels_15]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_15 (q : Equiv.Perm (Fin 49)) : Sy q 15 = Y (q 14) + Y (q 29) + Y (q 44) := by
  unfold Sy; rw [labels_15]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_16 : univ.filter (fun j : Fin 49 => 16 ∣ j.val + 1) = {15, 31, 47} := by decide +kernel
private lemma Sx_16 (q : Equiv.Perm (Fin 49)) : Sx q 16 = X (q 15) + X (q 31) + X (q 47) := by
  unfold Sx; rw [labels_16]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_16 (q : Equiv.Perm (Fin 49)) : Sy q 16 = Y (q 15) + Y (q 31) + Y (q 47) := by
  unfold Sy; rw [labels_16]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_17 : univ.filter (fun j : Fin 49 => 17 ∣ j.val + 1) = {16, 33} := by decide +kernel
private lemma Sx_17 (q : Equiv.Perm (Fin 49)) : Sx q 17 = X (q 16) + X (q 33) := by
  unfold Sx; rw [labels_17]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_17 (q : Equiv.Perm (Fin 49)) : Sy q 17 = Y (q 16) + Y (q 33) := by
  unfold Sy; rw [labels_17]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_18 : univ.filter (fun j : Fin 49 => 18 ∣ j.val + 1) = {17, 35} := by decide +kernel
private lemma Sx_18 (q : Equiv.Perm (Fin 49)) : Sx q 18 = X (q 17) + X (q 35) := by
  unfold Sx; rw [labels_18]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_18 (q : Equiv.Perm (Fin 49)) : Sy q 18 = Y (q 17) + Y (q 35) := by
  unfold Sy; rw [labels_18]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_19 : univ.filter (fun j : Fin 49 => 19 ∣ j.val + 1) = {18, 37} := by decide +kernel
private lemma Sx_19 (q : Equiv.Perm (Fin 49)) : Sx q 19 = X (q 18) + X (q 37) := by
  unfold Sx; rw [labels_19]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_19 (q : Equiv.Perm (Fin 49)) : Sy q 19 = Y (q 18) + Y (q 37) := by
  unfold Sy; rw [labels_19]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_20 : univ.filter (fun j : Fin 49 => 20 ∣ j.val + 1) = {19, 39} := by decide +kernel
private lemma Sx_20 (q : Equiv.Perm (Fin 49)) : Sx q 20 = X (q 19) + X (q 39) := by
  unfold Sx; rw [labels_20]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_20 (q : Equiv.Perm (Fin 49)) : Sy q 20 = Y (q 19) + Y (q 39) := by
  unfold Sy; rw [labels_20]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_21 : univ.filter (fun j : Fin 49 => 21 ∣ j.val + 1) = {20, 41} := by decide +kernel
private lemma Sx_21 (q : Equiv.Perm (Fin 49)) : Sx q 21 = X (q 20) + X (q 41) := by
  unfold Sx; rw [labels_21]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_21 (q : Equiv.Perm (Fin 49)) : Sy q 21 = Y (q 20) + Y (q 41) := by
  unfold Sy; rw [labels_21]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_22 : univ.filter (fun j : Fin 49 => 22 ∣ j.val + 1) = {21, 43} := by decide +kernel
private lemma Sx_22 (q : Equiv.Perm (Fin 49)) : Sx q 22 = X (q 21) + X (q 43) := by
  unfold Sx; rw [labels_22]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_22 (q : Equiv.Perm (Fin 49)) : Sy q 22 = Y (q 21) + Y (q 43) := by
  unfold Sy; rw [labels_22]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_23 : univ.filter (fun j : Fin 49 => 23 ∣ j.val + 1) = {22, 45} := by decide +kernel
private lemma Sx_23 (q : Equiv.Perm (Fin 49)) : Sx q 23 = X (q 22) + X (q 45) := by
  unfold Sx; rw [labels_23]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_23 (q : Equiv.Perm (Fin 49)) : Sy q 23 = Y (q 22) + Y (q 45) := by
  unfold Sy; rw [labels_23]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_24 : univ.filter (fun j : Fin 49 => 24 ∣ j.val + 1) = {23, 47} := by decide +kernel
private lemma Sx_24 (q : Equiv.Perm (Fin 49)) : Sx q 24 = X (q 23) + X (q 47) := by
  unfold Sx; rw [labels_24]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_24 (q : Equiv.Perm (Fin 49)) : Sy q 24 = Y (q 23) + Y (q 47) := by
  unfold Sy; rw [labels_24]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Xf_0 : X 0 = -6 := by decide
private lemma Yf_0 : Y 0 = -6 := by decide
private lemma Xf_1 : X 1 = -6 := by decide
private lemma Yf_1 : Y 1 = -4 := by decide
private lemma Xf_2 : X 2 = -6 := by decide
private lemma Yf_2 : Y 2 = -2 := by decide
private lemma Xf_3 : X 3 = -6 := by decide
private lemma Yf_3 : Y 3 = 0 := by decide
private lemma Xf_4 : X 4 = -6 := by decide
private lemma Yf_4 : Y 4 = 2 := by decide
private lemma Xf_5 : X 5 = -6 := by decide
private lemma Yf_5 : Y 5 = 4 := by decide
private lemma Xf_6 : X 6 = -6 := by decide
private lemma Yf_6 : Y 6 = 6 := by decide
private lemma Xf_7 : X 7 = -4 := by decide
private lemma Yf_7 : Y 7 = -6 := by decide
private lemma Xf_8 : X 8 = -4 := by decide
private lemma Yf_8 : Y 8 = -4 := by decide
private lemma Xf_9 : X 9 = -4 := by decide
private lemma Yf_9 : Y 9 = -2 := by decide
private lemma Xf_10 : X 10 = -4 := by decide
private lemma Yf_10 : Y 10 = 0 := by decide
private lemma Xf_11 : X 11 = -4 := by decide
private lemma Yf_11 : Y 11 = 2 := by decide
private lemma Xf_12 : X 12 = -4 := by decide
private lemma Yf_12 : Y 12 = 4 := by decide
private lemma Xf_13 : X 13 = -4 := by decide
private lemma Yf_13 : Y 13 = 6 := by decide
private lemma Xf_14 : X 14 = -2 := by decide
private lemma Yf_14 : Y 14 = -6 := by decide
private lemma Xf_15 : X 15 = -2 := by decide
private lemma Yf_15 : Y 15 = -4 := by decide
private lemma Xf_16 : X 16 = -2 := by decide
private lemma Yf_16 : Y 16 = -2 := by decide
private lemma Xf_17 : X 17 = -2 := by decide
private lemma Yf_17 : Y 17 = 0 := by decide
private lemma Xf_18 : X 18 = -2 := by decide
private lemma Yf_18 : Y 18 = 2 := by decide
private lemma Xf_19 : X 19 = -2 := by decide
private lemma Yf_19 : Y 19 = 4 := by decide
private lemma Xf_20 : X 20 = -2 := by decide
private lemma Yf_20 : Y 20 = 6 := by decide
private lemma Xf_21 : X 21 = 0 := by decide
private lemma Yf_21 : Y 21 = -6 := by decide
private lemma Xf_22 : X 22 = 0 := by decide
private lemma Yf_22 : Y 22 = -4 := by decide
private lemma Xf_23 : X 23 = 0 := by decide
private lemma Yf_23 : Y 23 = -2 := by decide
private lemma Xf_24 : X 24 = 0 := by decide
private lemma Yf_24 : Y 24 = 0 := by decide
private lemma Xf_25 : X 25 = 0 := by decide
private lemma Yf_25 : Y 25 = 2 := by decide
private lemma Xf_26 : X 26 = 0 := by decide
private lemma Yf_26 : Y 26 = 4 := by decide
private lemma Xf_27 : X 27 = 0 := by decide
private lemma Yf_27 : Y 27 = 6 := by decide
private lemma Xf_28 : X 28 = 2 := by decide
private lemma Yf_28 : Y 28 = -6 := by decide
private lemma Xf_29 : X 29 = 2 := by decide
private lemma Yf_29 : Y 29 = -4 := by decide
private lemma Xf_30 : X 30 = 2 := by decide
private lemma Yf_30 : Y 30 = -2 := by decide
private lemma Xf_31 : X 31 = 2 := by decide
private lemma Yf_31 : Y 31 = 0 := by decide
private lemma Xf_32 : X 32 = 2 := by decide
private lemma Yf_32 : Y 32 = 2 := by decide
private lemma Xf_33 : X 33 = 2 := by decide
private lemma Yf_33 : Y 33 = 4 := by decide
private lemma Xf_34 : X 34 = 2 := by decide
private lemma Yf_34 : Y 34 = 6 := by decide
private lemma Xf_35 : X 35 = 4 := by decide
private lemma Yf_35 : Y 35 = -6 := by decide
private lemma Xf_36 : X 36 = 4 := by decide
private lemma Yf_36 : Y 36 = -4 := by decide
private lemma Xf_37 : X 37 = 4 := by decide
private lemma Yf_37 : Y 37 = -2 := by decide
private lemma Xf_38 : X 38 = 4 := by decide
private lemma Yf_38 : Y 38 = 0 := by decide
private lemma Xf_39 : X 39 = 4 := by decide
private lemma Yf_39 : Y 39 = 2 := by decide
private lemma Xf_40 : X 40 = 4 := by decide
private lemma Yf_40 : Y 40 = 4 := by decide
private lemma Xf_41 : X 41 = 4 := by decide
private lemma Yf_41 : Y 41 = 6 := by decide
private lemma Xf_42 : X 42 = 6 := by decide
private lemma Yf_42 : Y 42 = -6 := by decide
private lemma Xf_43 : X 43 = 6 := by decide
private lemma Yf_43 : Y 43 = -4 := by decide
private lemma Xf_44 : X 44 = 6 := by decide
private lemma Yf_44 : Y 44 = -2 := by decide
private lemma Xf_45 : X 45 = 6 := by decide
private lemma Yf_45 : Y 45 = 0 := by decide
private lemma Xf_46 : X 46 = 6 := by decide
private lemma Yf_46 : Y 46 = 2 := by decide
private lemma Xf_47 : X 47 = 6 := by decide
private lemma Yf_47 : Y 47 = 4 := by decide
private lemma Xf_48 : X 48 = 6 := by decide
private lemma Yf_48 : Y 48 = 6 := by decide

namespace L0
private def U : Fin 49 → ℤ := f49 (f7 (-234802) (-210226) (-273722) (-213994) (-191865) 0 1) (f7 (-108093) (-132533) 0 (-178879) 1071616 0 1) (f7 0 50333 (-208731) 1084928 (-186559) 1098240 978432) (f7 1 (-188590) 1852416 (-200238) (-133291) 1 1) (f7 (-234802) 1311232 (-234802) 1 0 (-143470) 1) (f7 1870848 (-234802) (-145162) (-94326) 1257984 (-234802) 1889280) (f7 (-234802) 1 1138176 (-95717) (-234802) 2073600 (-179995))
private def V : Fin 49 → ℤ := f49 (f7 0 0 698403 633852 697983 0 0) (f7 0 575370 413375 366761 412955 574950 0) (f7 695468 413375 284978 259890 284978 412271 698654) (f7 635213 368503 259890 234802 259890 368592 636334) (f7 705388 416091 284978 259890 284978 414987 701047) (f7 0 580421 415407 368792 414987 576981 914551) (f7 0 0 706982 640934 710062 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 9216 4096 1024 0 0) (f7 0 17408 10240 5120 2048 1024 0) (f7 29696 20480 13312 8192 5120 4096 5120) (f7 34816 25600 18432 13312 10240 9216 10240) (f7 41984 32768 25600 20480 17408 16384 17408) (f7 0 41984 34816 29696 26624 25600 26624) (f7 0 0 46080 40960 37888 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 2264 1132 (-4794) 0 0) (f7 0 1510 377 0 (-377) 0 0) (f7 1510 377 (-755) (-1132) (-755) (-377) 0) (f7 1132 (-15394) (-1132) (-104954) (-71837) (-17413) 377) (f7 755 (-377) (-755) (-1132) (-755) 377 755) (f7 0 0 (-377) 0 377 1510 377) (f7 0 0 0 377 755 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 1887 755 377 0 0) (f7 0 1132 0 (-13520) (-755) (-377) 0) (f7 1132 0 (-1132) (-1510) (-1132) (-755) (-1687)) (f7 755 (-15771) (-1510) (-105331) (-1510) (-377) 0) (f7 377 (-755) (-37442) (-1510) (-34698) 0 377) (f7 0 (-377) (-755) (-377) 0 1132 0) (f7 0 0 (-377) 0 377 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 313 10553 24889 0 0) (f7 0 (-24263) (-18119) (-7879) 6457 24889 0) (f7 (-40647) (-38599) (-32455) (-22215) (-7879) 10553 33081) (f7 (-50887) (-48839) (-42695) (-32455) (-18119) 313 22841) (f7 (-57031) (-54983) (-48839) (-38599) (-24263) (-5831) 16697) (f7 0 (-57031) (-50887) (-40647) (-26311) (-7879) 14649) (f7 0 0 (-48839) (-38599) (-24263) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 2719 0 2719 0 0) (f7 0 13326 5169 (-59379) 0 2719 0) (f7 29639 (-45050) 7888 0 (-2719) (-5438) (-2719)) (f7 37795 24201 (-171403) 2719 (-5438) (-8157) (-5438)) (f7 (-1297) (-45373) (-127752) 5438 (-2719) (-55295) (-2719)) (f7 0 46221 (-55295) (-76502) (-55295) 2719 5438) (f7 0 0 22533 27189 19032 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 10607 7888 10607 0 0) (f7 0 16044 7888 5169 2450 5169 0) (f7 32358 18763 (-210398) (-270538) (-269) 2450 0) (f7 40514 (-132713) 13326 (-330203) 2450 (-269) 2450) (f7 54109 (-87987) (-202835) (-262976) 5169 2450 5169) (f7 0 (-30655) (-111604) (-150219) 13326 (-44061) 13326) (f7 0 0 (-533) (-19714) 26920 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 204800 200704 204800 0 0) (f7 0 163840 151552 147456 151552 163840 0) (f7 139264 118784 106496 102400 106496 118784 139264) (f7 102400 81920 69632 65536 69632 81920 102400) (f7 73728 53248 40960 36864 40960 53248 73728) (f7 0 32768 20480 16384 20480 32768 53248) (f7 0 0 8192 4096 8192 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 17169 58771 52919 0 0) (f7 0 47017 35263 (-58785) 33329 29410 0) (f7 47017 27427 15672 (-205859) 15672 (-61983) 21574) (f7 35263 (-71715) 3918 0 3918 (-89958) 17656) (f7 31345 11754 0 (-3918) (-155507) 11754 21574) (f7 0 15672 3918 0 3918 958 33329) (f7 0 0 15672 11754 15672 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 37664 32249 41165 0 0) (f7 0 35263 23509 19590 (-74718) 17656 0) (f7 11260 15672 3918 0 (-169655) 5902 9820) (f7 23509 3918 (-7836) (-11754) (-7836) 1984 5902) (f7 19590 0 (-170342) (-215220) (-167262) (-74060) 9820) (f7 0 3918 (-7836) (-11754) (-7836) (-10797) 21574) (f7 0 0 3918 0 3918 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 10908 (-51873) 11328 0 0) (f7 0 (-5476) 2716 10282 3136 (-4371) 0) (f7 (-72016) 2716 10908 (-9686) 10908 3821 12013) (f7 (-53234) 8192 16384 (-26070) 16384 8192 (-54355)) (f7 (-81936) 0 8192 (-9686) 8192 1105 (-77595)) (f7 0 (-39913) 685 8192 1105 (-7087) 1105) (f7 0 0 (-83531) 0 8192 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 (-8192) 0 7507 0 0) (f7 0 7087 (-1105) (-8192) (-685) 7507 0) (f7 (-14397) (-1105) (-8192) 0 (-8192) 0 0) (f7 (-3821) (-8192) (-16384) (-8192) (-16384) (-8192) 0) (f7 (-12013) (-3821) (-10908) (-2716) (-10908) (-2716) (-19976)) (f7 0 4371 (-3136) (-10282) (-2716) 5476 13668) (f7 0 0 (-11328) (-3136) (-10908) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 (-9216) 0 0 0) (f7 0 (-18432) (-9216) 0 (-8796) (-17327) 0) (f7 (-18432) (-9216) (-2716) (-29810) 420 (-8111) (-17327)) (f7 (-11932) (-2716) (-11932) (-2716) 7605 (-7953) (-17169)) (f7 (-21148) (-11932) (-2716) 6500 (-11378) (-10827) (-7953)) (f7 0 (-16677) (-11247) (-5260) (-10827) (-20043) (-10827)) (f7 0 0 (-5260) (-14476) (-5260) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 5260 14476 5260 0 0) (f7 0 20043 10827 2716 11247 16677 0) (f7 7953 10827 (-28199) (-58919) (-28199) 11932 21148) (f7 17169 1611 (-58919) 1611 11932 2716 11932) (f7 17327 8111 (-420) (-58919) (-28199) 9216 18432) (f7 0 17327 8796 0 9216 18432 (-43884)) (f7 0 0 0 9216 0 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 9547 11514 10127 0 0) (f7 0 5614 7580 (-67137) 8160 6193 0) (f7 5614 (-50808) (-127632) 4226 6193 4226 5524) (f7 3647 5614 3647 (-207561) 4226 6193 7491) (f7 1967 0 1967 (-162400) (-120327) 4226 9405) (f7 0 (-1967) 0 (-1674) (-3640) (-1674) 4226) (f7 0 0 (-1967) (-3640) (-5607) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 3640 1674 0 0 0) (f7 0 (-7438) (-2260) (-111317) (-1967) 0 0) (f7 (-11371) (-9405) (-4226) (-264456) (-3933) (-5614) (-3933)) (f7 (-9458) (-8160) (-6193) (-323563) (-5614) (-7580) (-5614)) (f7 (-7491) (-6193) (-8160) (-6193) (-237172) (-5614) (-7580)) (f7 0 (-8160) (-10127) (-11514) (-9547) (-7580) (-5614)) (f7 0 0 (-12093) (-13480) (-11514) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 2031 1030 12224 0 0) (f7 0 2031 13295 12294 16735 (-5431) 0) (f7 (-30717) 13295 24559 13295 5471 16735 (-33903)) (f7 (-712) 10552 13295 0 13295 10463 (-801)) (f7 0 11264 0 0 (-1155) 11684 710) (f7 0 0 11264 10262 11684 420 0) (f7 0 0 0 (-1002) 0 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 (-420) 1002 0 0 0) (f7 0 (-420) (-18138) (-10262) (-11264) 0 0) (f7 (-710) (-11684) (-69452) (-104268) (-2031) (-11264) 0) (f7 801 (-10463) (-104268) (-2031) (-13295) (-10552) 712) (f7 (-5471) (-16735) (-5471) (-13295) (-69452) (-13295) (-2031)) (f7 0 (-5471) (-16735) (-12294) (-19749) (-2031) 9233) (f7 0 0 (-12224) (-1030) (-2031) 0 0)
private def a0 : Fin 7 → ℤ := f7 (-80358) (-80358) (-83383) (-86974) (-96322) (-86974) (-86974)
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-62095)
private def a2 : Fin 7 → ℤ := f7 0 0 (-3804) 0 (-5781) 0 0
private def a3 : Fin 7 → ℤ := f7 128082 128082 128082 128082 128082 128082 128082
private def a4 : Fin 7 → ℤ := f7 (-128082) (-128082) (-131874) (-128082) (-133863) (-128082) (-128082)
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 0 0 0 (-893) 0 0 0
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 (-40615) 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 (-5359) 0 0
private def a7 : Fin 7 → ℤ := f7 9038 6244 2678 2686 2695 2703 2711
private def a8 : Fin 7 → ℤ := f7 6335 3541 (-25) (-16) (-8) 0 8
private def a9 : Fin 7 → ℤ := f7 216 (-655) (-1526) (-2397) (-1815) (-2686) (-5373)
private def a10 : Fin 7 → ℤ := f7 871 0 (-871) (-2032) (-2613) (-2322) (-2902)
private def a11 : Fin 7 → ℤ := f7 2321 1740 1160 579 (-1) (-582) 0
private def a12 : Fin 7 → ℤ := f7 1160 289 871 0 (-871) (-1742) (-2613)
private def a13 : Fin 7 → ℤ := f7 0 (-871) (-1742) (-2613) (-3484) (-2902) (-3773)
private def b7 : Fin 7 → ℤ := f7 6762 4067 1372 0 (-1372) 5997 4624
private def b8 : Fin 7 → ℤ := f7 3619 2695 0 (-1372) (-2745) 4624 3252
private def b9 : Fin 7 → ℤ := f7 73504 73504 73504 73504 73504 73504 58659
private def b10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b12 : Fin 7 → ℤ := f7 (-73504) (-73504) (-73504) (-73504) (-73504) (-73504) (-73504)
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a14 : Fin 7 → ℤ := f7 (-23504) (-57074) (-25849) (-28436) (-28242) (-30780) (-30586)
private def a15 : Fin 7 → ℤ := f7 3252 32963 33157 25154 30764 28226 28420
private def a16 : Fin 7 → ℤ := f7 31809 28737 28042 26344 25648 25266 24727
private def a17 : Fin 7 → ℤ := f7 (-14247) (-3991) (-1024) 0 1352 (-6022) (-32132)
private def a18 : Fin 7 → ℤ := f7 (-157412) (-156388) (-153421) (-150454) (-147487) (-144415) (-143391)
private def a19 : Fin 7 → ℤ := f7 117397 98762 119774 122741 125813 128780 131418
private def b14 : Fin 7 → ℤ := f7 (-565) (-21725) 0 (-4274) (-3080) (-3571) (-2311)
private def b15 : Fin 7 → ℤ := f7 2515 2620 3080 (-1194) 0 (-490) 769
private def b16 : Fin 7 → ℤ := f7 4104 2048 1024 0 994 1989 2983
private def b17 : Fin 7 → ℤ := f7 44843 49963 52930 52168 53350 54374 53320
private def b18 : Fin 7 → ℤ := f7 (-15306) (-13180) (-10213) (-5093) 27 0 5120
private def b19 : Fin 7 → ℤ := f7 (-57026) (-56002) (-53035) (-64017) (-47942) (-51077) (-39750)
private def a20 : Fin 7 → ℤ := f7 6833 6833 6833 6833 6833 6833 6833
private def a21 : Fin 7 → ℤ := f7 (-19981) (-32792) (-19981) (-19981) (-19981) (-19981) (-47154)
private def a22 : Fin 7 → ℤ := f7 13148 (-14249) 13148 13148 0 13148 13148
private def a23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 (-276888) (-243481) (-243481) (-243536) (-243481) (-243481) (-243481)
private def b21 : Fin 7 → ℤ := f7 0 (-7361) 0 0 0 0 0
private def b22 : Fin 7 → ℤ := f7 243481 243481 243481 243481 243481 243481 243481
private def b23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a25 : Fin 7 → ℤ := f7 228 (-1522) 1750 0 (-643) 759 (-991)
private def a26 : Fin 7 → ℤ := f7 (-4413) (-6163) (-6807) (-5405) (-7155) (-3883) (-5633)
private def a27 : Fin 7 → ℤ := f7 2374 1377 1720 0 (-996) (-654) (-2374)
private def a28 : Fin 7 → ℤ := f7 7110 7452 6456 4736 5078 4082 2362
private def a29 : Fin 7 → ℤ := f7 (-22355) 0 342 (-1377) (-2374) (-2031) (-14069)
private def b25 : Fin 7 → ℤ := f7 (-2506) (-2253) (-409) (-685) 11 1413 3256
private def b26 : Fin 7 → ℤ := f7 (-2097) (-1844) 0 (-275) 420 1822 3665
private def b27 : Fin 7 → ℤ := f7 54170 54512 54855 54932 55275 55617 55695
private def b28 : Fin 7 → ℤ := f7 (-58178) (-58100) (-57758) (-57415) (-57337) (-56995) (-56653)
private def b29 : Fin 7 → ℤ := f7 (-1789) (-762) (-420) (-342) 0 342 (-1369)
private def a30 : Fin 7 → ℤ := f7 (-844) 0 4120 0 (-2153) (-1309) 2811
private def a31 : Fin 7 → ℤ := f7 38466 34346 32193 33036 37157 0 31600
private def a32 : Fin 7 → ℤ := f7 (-6931) (-3089) 2031 142 (-685) (-5120) (-10240)
private def a33 : Fin 7 → ℤ := f7 5120 0 (-4435) (-5262) (-7151) (-2031) 1811
private def b30 : Fin 7 → ℤ := f7 (-24241) (-26208) (-25274) (-27240) (-26306) (-28273) (-27338)
private def b31 : Fin 7 → ℤ := f7 0 (-1967) (-1032) (-2999) (-2065) (-4031) (-3097)
private def b32 : Fin 7 → ℤ := f7 (-11581) (-7493) (-3406) (-2521) (-2462) (-7582) (-12702)
private def b33 : Fin 7 → ℤ := f7 1121 (-3999) (-11659) (-9060) (-11239) (-4088) 0
private def a34 : Fin 7 → ℤ := f7 (-122324) (-122354) (-123339) (-123370) (-179781) (-124385) (-124416)
private def a35 : Fin 7 → ℤ := f7 31 0 (-985) (-1016) (-3208) (-2031) (-56573)
private def a36 : Fin 7 → ℤ := f7 (-7140) (-8125) (-8156) (-9141) (-9171) (-10157) (-11142)
private def a37 : Fin 7 → ℤ := f7 2062 2031 1046 1016 31 0 (-985)
private def a38 : Fin 7 → ℤ := f7 9141 8156 8125 7140 7110 6125 6094
private def b34 : Fin 7 → ℤ := f7 3896 1848 3080 1032 0 (-2048) (-1154)
private def b35 : Fin 7 → ℤ := f7 1032 0 (-2048) (-815) (-2863) (-1631) (-3679)
private def b36 : Fin 7 → ℤ := f7 815 (-1233) (-2265) (-4313) (-3419) (-5128) (-4573)
private def b37 : Fin 7 → ℤ := f7 7374 6342 4294 5526 3478 4711 2663
private def b38 : Fin 7 → ℤ := f7 (-1631) (-3679) (-6656) (-6759) (-6342) (-8390) (-6342)
private def a39 : Fin 7 → ℤ := f7 (-194515) (-194195) (-196777) (-197097) (-196777) (-196226) (-195906)
private def a40 : Fin 7 → ℤ := f7 1391 1711 (-871) (-1191) (-871) (-320) 0
private def a41 : Fin 7 → ℤ := f7 1191 (-520) (-2613) (-1391) (-1071) (-520) (-2118)
private def b39 : Fin 7 → ℤ := f7 (-46436) 2674 0 1514 (-1160) 3094 (-47557)
private def b40 : Fin 7 → ℤ := f7 1542 2674 0 1514 (-1160) 3094 420
private def b41 : Fin 7 → ℤ := f7 2254 (-420) 1094 (-1581) (-448) 0 1133
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a17 (xIdx s) + b17 (yIdx s)
  | 4 => a35 (xIdx s) + b35 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a20 (xIdx s) + a27 (xIdx s) + b20 (yIdx s) + b27 (yIdx s)
  | 7 => a16 (xIdx s) + b16 (yIdx s)
  | 8 => m1 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 9 => m3 s + a36 (xIdx s) + b36 (yIdx s)
  | 10 => a32 (xIdx s) + b32 (yIdx s)
  | 12 => a39 (xIdx s) + b39 (yIdx s)
  | 13 => m4 s + a21 (xIdx s) + a25 (xIdx s) + b21 (yIdx s) + b25 (yIdx s)
  | 14 => m6 s + a3 (xIdx s) + a11 (xIdx s) + a34 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b34 (yIdx s)
  | 15 => m7 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m9 s
  | 18 => m11 s
  | 21 => m13 s + a30 (xIdx s) + b30 (yIdx s)
  | 22 => m15 s
  | 24 => a37 (xIdx s) + b37 (yIdx s)
  | 25 => a40 (xIdx s) + b40 (yIdx s)
  | 26 => m2 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 27 => m5 s + a18 (xIdx s) + a22 (xIdx s) + a26 (xIdx s) + b18 (yIdx s) + b22 (yIdx s) + b26 (yIdx s)
  | 31 => m8 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => a5 (xIdx s) + a12 (xIdx s) + a33 (xIdx s) + b5 (yIdx s) + b12 (yIdx s) + b33 (yIdx s)
  | 33 => m10 s
  | 34 => a23 (xIdx s) + a28 (xIdx s) + a38 (xIdx s) + b23 (yIdx s) + b28 (yIdx s) + b38 (yIdx s)
  | 37 => m12 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a41 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b41 (yIdx s)
  | 43 => m14 s + a19 (xIdx s) + a31 (xIdx s) + b19 (yIdx s) + b31 (yIdx s)
  | 45 => m16 s
  | 48 => a24 (xIdx s) + a29 (xIdx s) + b24 (yIdx s) + b29 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 48 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 27 && s.val == 2)) && (!(i.val == 43 && s.val == 14)) && (!(i.val == 43 && s.val == 41))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 128 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 256 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 94 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ -363 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 512 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ -59079 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 679 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 2508 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 1024 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 979 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 17689 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 2048 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 2304 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 491 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -1954 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 2816 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -80358 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-4), fun _ => 0), (26, a8, 0, fun s => 673 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 217 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 6 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 44 * s ^ 2), (7, a16, 0, fun s => 512 * s ^ 2), (3, a17, 4, fun _ => 0), (27, a18, 0, fun _ => 0), (43, a19, 0, fun s => 256 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 17 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a20, 0, fun _ => 0), (13, a21, 0, fun _ => 0), (27, a22, 0, fun _ => 0), (34, a23, 0, fun _ => 0), (48, a24, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a25, 6, fun _ => 0), (27, a26, 0, fun s => 88 * s ^ 2), (6, a27, (-6), fun _ => 0), (34, a28, 0, fun _ => 0), (48, a29, 0, fun s => 429 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ -624 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a30, 0, fun _ => 0), (43, a31, 0, fun s => 249 * s ^ 2), (10, a32, 0, fun _ => 0), (32, a33, 0, fun s => 1280 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 36171 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a34, (-8), fun _ => 0), (4, a35, 0, fun _ => 0), (9, a36, 0, fun _ => 0), (24, a37, 0, fun _ => 0), (34, a38, 0, fun s => 512 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ -126446 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a39, 0, fun _ => 0), (25, a40, 0, fun _ => 0), (38, a41, 0, fun s => 1536 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ -195906 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun _ => 0), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-4), fun _ => 0), (26, b8, 0, fun s => 673 * s ^ 2), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 4627 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 44 * s ^ 2), (7, b16, 2, fun s => 512 * s ^ 2), (3, b17, 4, fun _ => 0), (27, b18, 0, fun _ => 0), (43, b19, 0, fun s => 256 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 639 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b20, (-2), fun _ => 0), (13, b21, 0, fun _ => 0), (27, b22, 0, fun _ => 0), (34, b23, 0, fun _ => 0), (48, b24, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b25, (-6), fun _ => 0), (27, b26, 0, fun s => 88 * s ^ 2), (6, b27, 4, fun _ => 0), (34, b28, 0, fun _ => 0), (48, b29, 0, fun s => 85 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 10 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b30, 0, fun _ => 0), (43, b31, 0, fun s => 788 * s ^ 2), (10, b32, 0, fun _ => 0), (32, b33, 0, fun s => 1280 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -38917 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b34, 0, fun _ => 0), (4, b35, 0, fun _ => 0), (9, b36, 0, fun _ => 0), (24, b37, 0, fun _ => 0), (34, b38, 0, fun s => 512 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 217 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b39, 0, fun _ => 0), (25, b40, 0, fun _ => 0), (38, b41, 0, fun s => 1536 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ 4189 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 11148088 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 18582963 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq23 : q 23 = 48) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_27_2 : q 27 ≠ 2) (hne_43_14 : q 43 ≠ 14) (hne_43_41 : q 43 ≠ 41) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 27 && (q i).val == 2)) = true := by
      by_cases hi : i = 27
      · subst hi; have : ((q 27).val == 2) = false := beq_false_of_ne (fun e => hne_27_2 (Fin.ext e)); simp [this]
      · have : (i.val == 27) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 43 && (q i).val == 14)) = true := by
      by_cases hi : i = 43
      · subst hi; have : ((q 43).val == 14) = false := beq_false_of_ne (fun e => hne_43_14 (Fin.ext e)); simp [this]
      · have : (i.val == 43) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (!(i.val == 43 && (q i).val == 41)) = true := by
      by_cases hi : i = 43
      · subst hi; have : ((q 43).val == 41) = false := beq_false_of_ne (fun e => hne_43_41 (Fin.ext e)); simp [this]
      · have : (i.val == 43) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, Bool.and_true]
  have hlink : ∀ i : Fin 49, 128 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
    by_cases hk20 : i = 20
    · subst hk20; rw [hq20]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 128 * (∑ i : Fin 49, W i * R (q i)) ≤ 29731051 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 128 * W i * R (q i)) = 128 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 256 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 94 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -363 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 512 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ -59079 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_14 : (m4 (q 13) + m5 (q 27)) - 679 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 2508 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_15 : m6 (q 14) - 1024 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m7 (q 15) + m8 (q 31)) - 979 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 17689 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m9 (q 16) + m10 (q 33)) - 2048 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m11 (q 18) + m12 (q 37)) - 2304 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : (m13 (q 21) + m14 (q 43)) - 491 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ -1954 := by
    have hne : q 21 ≠ q 43 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_22_ok (q 21) (q 43) hne (hokS 21 (by decide)) (hokS 43 (by decide))
    have heq : (Sx q 22 ^ 2 + Sy q 22 ^ 2) = (0 + X (q 21) + X (q 43)) ^ 2 + (0 + Y (q 21) + Y (q 43)) ^ 2 := by
      rw [Sx_22, Sy_22]; try ring
    rw [heq]; linarith
  have h2d_23 : (m15 (q 22) + m16 (q 45)) - 2816 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (0) ≤ -80358 := by
    convert chainVal_zero_le_dpList xq sx0 (-80358) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (673 * Sx q 9 ^ 2 + 217 * Sx q 3 ^ 2) ≤ 6 := by
    convert chainVal_zero_le_dpList xq sx1 6 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27) + a19 (xq 43)) - (44 * Sx q 16 ^ 2 + 512 * Sx q 8 ^ 2 + 256 * Sx q 4 ^ 2) ≤ 17 := by
    convert chainVal_zero_le_dpList xq sx2 17 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq35, hq39, hq47, Xf_35, Xf_47, Xf_48, Xf_6, Xf_1, Xf_0]; ring
  have hcx_3 : (a20 (xq 6) + a21 (xq 13) + a22 (xq 27) + a23 (xq 34) + a24 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a25 (xq 13) + a26 (xq 27) + a27 (xq 6) + a28 (xq 34) + a29 (xq 48)) - (88 * Sx q 14 ^ 2 + 429 * Sx q 7 ^ 2) ≤ -624 := by
    convert chainVal_zero_le_dpList xq sx4 (-624) dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq20, hq41, Xf_5, Xf_42]; ring
  have hcx_5 : (a30 (xq 21) + a31 (xq 43) + a32 (xq 10) + a33 (xq 32)) - (249 * Sx q 22 ^ 2 + 1280 * Sx q 11 ^ 2) ≤ 36171 := by
    convert chainVal_zero_le_dpList xq sx5 36171 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11]; ring
  have hcx_6 : (a34 (xq 14) + a35 (xq 4) + a36 (xq 9) + a37 (xq 24) + a38 (xq 34)) - (512 * Sx q 5 ^ 2) ≤ -126446 := by
    convert chainVal_zero_le_dpList xq sx6 (-126446) dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_7 : (a39 (xq 12) + a40 (xq 25) + a41 (xq 38)) - (1536 * Sx q 13 ^ 2) ≤ -195906 := by
    convert chainVal_zero_le_dpList xq sx7 (-195906) dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (673 * Sy q 9 ^ 2) ≤ 4627 := by
    convert chainVal_zero_le_dpList yq sy1 4627 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, hq44, Yf_43, Yf_6, Yf_7]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27) + b19 (yq 43)) - (44 * Sy q 16 ^ 2 + 512 * Sy q 8 ^ 2 + 256 * Sy q 4 ^ 2) ≤ 639 := by
    convert chainVal_zero_le_dpList yq sy2 639 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq35, hq39, hq47, Yf_35, Yf_47, Yf_48, Yf_6, Yf_1, Yf_0]; ring
  have hcy_3 : (b20 (yq 6) + b21 (yq 13) + b22 (yq 27) + b23 (yq 34) + b24 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b25 (yq 13) + b26 (yq 27) + b27 (yq 6) + b28 (yq 34) + b29 (yq 48)) - (88 * Sy q 14 ^ 2 + 85 * Sy q 7 ^ 2) ≤ 10 := by
    convert chainVal_zero_le_dpList yq sy4 10 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_14, Sy_7, hq20, hq41, Yf_5, Yf_42]; ring
  have hcy_5 : (b30 (yq 21) + b31 (yq 43) + b32 (yq 10) + b33 (yq 32)) - (788 * Sy q 22 ^ 2 + 1280 * Sy q 11 ^ 2) ≤ -38917 := by
    convert chainVal_zero_le_dpList yq sy5 (-38917) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11]; ring
  have hcy_6 : (b34 (yq 14) + b35 (yq 4) + b36 (yq 9) + b37 (yq 24) + b38 (yq 34)) - (512 * Sy q 5 ^ 2) ≤ 217 := by
    convert chainVal_zero_le_dpList yq sy6 217 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_7 : (b39 (yq 12) + b40 (yq 25) + b41 (yq 38)) - (1536 * Sy q 13 ^ 2) ≤ 4189 := by
    convert chainVal_zero_le_dpList yq sy7 4189 dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_21 : 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) = 48 := by
    rw [Sx_21, Sy_21, hq20, hq41, Xf_5, Xf_42, Yf_5, Yf_42]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9)) + (m4 (q 13) + m5 (q 27)) + (m6 (q 14)) + (m7 (q 15) + m8 (q 31)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 21) + m14 (q 43)) + (m15 (q 22) + m16 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27) + a19 (xq 43)) + (a20 (xq 6) + a21 (xq 13) + a22 (xq 27) + a23 (xq 34) + a24 (xq 48)) + (a25 (xq 13) + a26 (xq 27) + a27 (xq 6) + a28 (xq 34) + a29 (xq 48)) + (a30 (xq 21) + a31 (xq 43) + a32 (xq 10) + a33 (xq 32)) + (a34 (xq 14) + a35 (xq 4) + a36 (xq 9) + a37 (xq 24) + a38 (xq 34)) + (a39 (xq 12) + a40 (xq 25) + a41 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27) + b19 (yq 43)) + (b20 (yq 6) + b21 (yq 13) + b22 (yq 27) + b23 (yq 34) + b24 (yq 48)) + (b25 (yq 13) + b26 (yq 27) + b27 (yq 6) + b28 (yq 34) + b29 (yq 48)) + (b30 (yq 21) + b31 (yq 43) + b32 (yq 10) + b33 (yq 32)) + (b34 (yq 14) + b35 (yq 4) + b36 (yq 9) + b37 (yq 24) + b38 (yq 34)) + (b39 (yq 12) + b40 (yq 25) + b41 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a35 (xq 4) + b35 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a20 (xq 6) + a27 (xq 6) + b20 (yq 6) + b27 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m1 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m3 (q 9) + a36 (xq 9) + b36 (yq 9)) + (a32 (xq 10) + b32 (yq 10)) + 0 + (a39 (xq 12) + b39 (yq 12)) + (m4 (q 13) + a21 (xq 13) + a25 (xq 13) + b21 (yq 13) + b25 (yq 13)) + (m6 (q 14) + a3 (xq 14) + a11 (xq 14) + a34 (xq 14) + b3 (yq 14) + b11 (yq 14) + b34 (yq 14)) + (m7 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + 0 + (m13 (q 21) + a30 (xq 21) + b30 (yq 21)) + (m15 (q 22)) + 0 + (a37 (xq 24) + b37 (yq 24)) + (a40 (xq 25) + b40 (yq 25)) + (m2 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + (m5 (q 27) + a18 (xq 27) + a22 (xq 27) + a26 (xq 27) + b18 (yq 27) + b22 (yq 27) + b26 (yq 27)) + 0 + 0 + 0 + (m8 (q 31) + a15 (xq 31) + b15 (yq 31)) + (a5 (xq 32) + a12 (xq 32) + a33 (xq 32) + b5 (yq 32) + b12 (yq 32) + b33 (yq 32)) + (m10 (q 33)) + (a23 (xq 34) + a28 (xq 34) + a38 (xq 34) + b23 (yq 34) + b28 (yq 34) + b38 (yq 34)) + 0 + 0 + (m12 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a41 (xq 38) + b6 (yq 38) + b13 (yq 38) + b41 (yq 38)) + 0 + 0 + 0 + 0 + (m14 (q 43) + a19 (xq 43) + a31 (xq 43) + b19 (yq 43) + b31 (yq 43)) + 0 + (m16 (q 45)) + 0 + 0 + (a24 (xq 48) + a29 (xq 48) + b24 (yq 48) + b29 (yq 48)) = _; abel
  have hbud : (256 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 94 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 512 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 679 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 1024 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 979 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 2048 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 2304 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 491 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 2816 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 673 * Sx q 9 ^ 2 + 217 * Sx q 3 ^ 2 + 44 * Sx q 16 ^ 2 + 512 * Sx q 8 ^ 2 + 256 * Sx q 4 ^ 2 + 88 * Sx q 14 ^ 2 + 429 * Sx q 7 ^ 2 + 249 * Sx q 22 ^ 2 + 1280 * Sx q 11 ^ 2 + 512 * Sx q 5 ^ 2 + 1536 * Sx q 13 ^ 2 + 673 * Sy q 9 ^ 2 + 44 * Sy q 16 ^ 2 + 512 * Sy q 8 ^ 2 + 256 * Sy q 4 ^ 2 + 88 * Sy q 14 ^ 2 + 85 * Sy q 7 ^ 2 + 788 * Sy q 22 ^ 2 + 1280 * Sy q 11 ^ 2 + 512 * Sy q 5 ^ 2 + 1536 * Sy q 13 ^ 2) + 11264 ≤ 128 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16), sq_nonneg (Sx q 22), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 (-6520) (-3448) (-2084) 16770 (-2132) 1 1) (f7 1 7481 0 0 133952 1 1) (f7 0 1 (-4149) 135616 (-3320) 137280 122304) (f7 1 860 231552 (-1603) 9527 1 2) (f7 (-6520) 163904 (-6520) 25639 20599 5723 47774) (f7 233856 (-6520) 7454 7198 157248 (-6520) 236160) (f7 (-6520) 130624 142272 9388 (-6520) 259200 1)
private def V : Fin 49 → ℤ := f49 (f7 0 0 63939 56257 64385 0 0) (f7 0 49197 28901 22882 28578 48972 0) (f7 64797 29135 12792 9656 12792 28578 64577) (f7 56902 23333 9656 6520 9656 23107 56691) (f7 65030 29368 12792 9656 12792 28812 64810) (f7 0 49431 29368 23288 29046 49108 0) (f7 0 0 65203 57075 65603 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 2595 1483 1112 0 0) (f7 0 2166 1053 371 0 371 0) (f7 2907 1053 (-5186) (-430) (-371) 0 (-371)) (f7 2029 682 (-430) (-801) (-430) (-59) (-1)) (f7 1658 545 (-59) (-9777) (-59) 312 (-372)) (f7 0 175 (-196) (-59) 312 1111 0) (f7 0 0 173 (-198) 173 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 101 1251 880 0 0) (f7 0 (-193) 313 (-58) (-232) 138 0) (f7 2167 313 (-799) (-1170) (-799) (-232) (-603)) (f7 1796 (-58) (-1170) (-14092) (-1170) (-371) (-234)) (f7 1425 313 (-799) (-1170) (-799) 0 (-605)) (f7 0 (-58) (-429) (-371) 0 371 0) (f7 0 0 (-59) (-430) (-59) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 22892 24172 25964 0 0) (f7 0 19820 20588 21868 23660 25964 0) (f7 17772 18028 18796 20076 21868 24172 26988) (f7 16492 16748 17516 18796 20588 22892 25708) (f7 15724 15980 16748 18028 19820 22124 24940) (f7 0 15724 16492 17772 19564 21868 0) (f7 0 0 16748 18028 19820 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 21588 21210 20842 0 0) (f7 0 22343 16002 20833 20455 20833 0) (f7 24609 15219 21588 0 20078 19700 20078) (f7 25741 23853 21966 20833 19700 19323 19700) (f7 27629 24986 5158 21210 4857 19700 20078) (f7 0 26874 24231 13691 21210 20833 0) (f7 0 0 26119 24231 23098 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 1510 1133 1510 0 0) (f7 0 2265 1133 755 378 755 0) (f7 4531 2643 1510 (-32132) 0 369 0) (f7 2493 3776 1888 (-38928) 369 (-9) (-378)) (f7 4531 (-8080) (-24648) (-31898) (-26529) 369 0) (f7 0 6796 4900 (-14473) (-11725) 1502 0) (f7 0 0 6787 2354 2331 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 25600 25088 25600 0 0) (f7 0 20480 18944 18432 18944 20480 0) (f7 17408 14848 13312 12800 13312 14848 17408) (f7 12800 10240 8704 8192 8704 10240 12800) (f7 9216 6656 5120 4608 5120 6656 9216) (f7 0 4096 2560 2048 2560 4096 0) (f7 0 0 1024 512 1024 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 2349 3456 2304 0 0) (f7 0 5376 3456 (-11951) (-8735) 0 0) (f7 (-270) (-10240) (-23065) (-28441) (-768) (-9322) (-768)) (f7 (-646) (-12708) (-28199) (-33575) (-1152) (-1536) (-1152)) (f7 (-270) (-10240) (-22831) (-1152) (-1536) (-1152) (-768)) (f7 0 0 (-10557) (-1536) (-1152) 0 0) (f7 0 0 (-768) (-1152) (-768) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 7296 885 4224 0 0) (f7 0 234 (-8637) (-11130) (-7914) 821 0) (f7 7296 4608 (-21145) 1536 (-20744) 768 1152) (f7 5376 (-10788) (-26279) (-31655) 0 384 768) (f7 1650 2304 (-20911) (-26287) (-20511) 0 1152) (f7 0 1920 768 (-11069) (-7914) 1152 0) (f7 0 0 1152 768 1152 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 145 1107 (-8395) 0 0) (f7 0 (-3576) 1169 2131 1491 (-3350) 0) (f7 (-8807) 935 1959 (-323) 2048 1491 (-8587)) (f7 701 1725 1024 3773 1024 2176 1152) (f7 1725 701 1725 1024 2048 1258 2176) (f7 0 (-323) 701 1725 1024 234 0) (f7 0 0 (-9213) 1024 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1024) 0 0 0) (f7 0 (-234) (-1024) (-1725) (-701) 323 0) (f7 (-3320) (-1258) (-5075) (-8659) (-1725) (-701) (-1725)) (f7 (-1152) (-2176) (-2749) 0 (-8659) (-1725) (-701)) (f7 (-467) (-1491) (-2048) (-8659) (-5075) (-935) 89) (f7 0 (-467) (-1491) (-2131) (-1169) (-145) 0) (f7 0 0 (-467) (-1107) (-145) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 2771 1619 (-6664) 0 0) (f7 0 (-2357) 1619 2771 1942 790 0) (f7 (-7076) 1386 1792 2944 1408 1942 (-6856)) (f7 1152 2304 1152 (-3200) (-896) 1973 (-4410)) (f7 2271 1152 2304 2944 2627 1709 557) (f7 0 (-2591) 1152 1792 1475 843 0) (f7 0 0 1792 (-4794) 1633 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 (-1633) (-640) (-1792) 0 0) (f7 0 (-843) (-1475) (-1792) (-1152) 0 0) (f7 (-557) (-1709) (-6294) (-10134) (-6294) (-1152) (-2271)) (f7 (-821) (-1973) (-1475) (-1792) (-1152) (-2304) (-1152)) (f7 (-790) (-1942) (-6294) (-10134) (-1792) (-1386) (-234)) (f7 0 (-790) (-1942) (-2771) (-1619) (-467) 0) (f7 0 0 (-790) (-1619) (-2771) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 19075 19075 19075 0 0) (f7 0 19075 19075 19075 19075 19075 0) (f7 19075 19075 19075 19075 19075 19075 19075) (f7 19075 19075 19075 19075 19075 19075 19075) (f7 19075 19075 19075 19075 19075 19075 19075) (f7 0 19075 19075 19075 19075 19075 0) (f7 0 0 19075 19075 19075 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 (-1408) (-929) (-5724) 0 0) (f7 0 (-1408) 0 479 323 (-1085) 0) (f7 (-1408) 0 1408 (-4563) (-1747) 323 (-1085)) (f7 (-4193) 95 0 1408 (-4563) 306 (-3982)) (f7 (-6369) (-136) (-1747) 1408 1263 89 (-6150)) (f7 0 (-1544) (-136) (-339) (-145) (-1319) 0) (f7 0 0 (-6542) (-1747) (-1553) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 1553 1747 1544 0 0) (f7 0 1319 145 0 (-526) 1544 0) (f7 1319 (-89) (-1263) (-1408) (-7204) (-526) 1544) (f7 1102 (-2769) (-11556) 0 0 (-2543) 1313) (f7 1085 (-1316) (-7204) 0 (-7204) 0 1408) (f7 0 1085 (-323) (-479) (-993) 1408 0) (f7 0 0 289 929 1408 0 0)
private def a0 : Fin 7 → ℤ := f7 102 128 (-83) 40 835 22 1329
private def a1 : Fin 7 → ℤ := f7 102 0 (-102) (-203) (-305) (-406) (-2371)
private def a2 : Fin 7 → ℤ := f7 203 102 0 (-102) (-203) (-305) (-406)
private def a3 : Fin 7 → ℤ := f7 609 508 406 305 203 102 0
private def a4 : Fin 7 → ℤ := f7 1117 1016 914 813 711 609 508
private def a5 : Fin 7 → ℤ := f7 (-406) (-508) (-609) (-711) (-813) (-914) (-1016)
private def a6 : Fin 7 → ℤ := f7 609 508 406 305 203 102 0
private def b0 : Fin 7 → ℤ := f7 3200 2048 1152 512 128 0 128
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-7663)
private def b2 : Fin 7 → ℤ := f7 (-2426) 0 (-839) 0 (-561) 0 0
private def b3 : Fin 7 → ℤ := f7 0 (-5423) 0 0 0 (-4299) 0
private def b4 : Fin 7 → ℤ := f7 6653 6653 6653 6653 6653 6653 6653
private def b5 : Fin 7 → ℤ := f7 (-6653) (-6653) (-6653) (-6653) (-6653) (-6653) (-6653)
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 (-38) 13 0 13 0 51 38
private def a8 : Fin 7 → ℤ := f7 (-51) 0 (-446) 0 (-13) 38 24
private def a9 : Fin 7 → ℤ := f7 (-141) (-62) (-88) (-84) (-35) (-62) (-5964)
private def a10 : Fin 7 → ℤ := f7 (-26) 0 (-34) (-15) (-42) (-31) (-4)
private def a11 : Fin 7 → ℤ := f7 (-49) (-64) (-53) (-53) (-68) (-42) (-15)
private def a12 : Fin 7 → ℤ := f7 4 (-22) (-11) 0 (-26) 0 26
private def a13 : Fin 7 → ℤ := f7 26 0 11 22 (-4) 22 49
private def b7 : Fin 7 → ℤ := f7 40 0 (-40) (-53) (-93) (-106) (-145)
private def b8 : Fin 7 → ℤ := f7 198 159 (-720) 106 66 53 13
private def b9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b10 : Fin 7 → ℤ := f7 12852 12852 12852 12852 12852 12852 12852
private def b11 : Fin 7 → ℤ := f7 (-12852) (-12852) (-12852) (-12852) (-12852) (-12852) (-12852)
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a14 : Fin 7 → ℤ := f7 (-1077) (-632) 1244 234 1010 0 776
private def a15 : Fin 7 → ℤ := f7 (-181) (-1191) (-415) (-1425) (-648) (-1658) (-882)
private def a16 : Fin 7 → ℤ := f7 1597 723 339 490 106 490 896
private def a17 : Fin 7 → ℤ := f7 (-256) (-362) (-234) (-595) (-467) (-339) (-979)
private def a18 : Fin 7 → ℤ := f7 (-106) (-234) (-339) (-211) (-317) (-957) (-1341)
private def b14 : Fin 7 → ℤ := f7 27030 26262 27589 26821 27188 25900 27747
private def b15 : Fin 7 → ℤ := f7 1130 362 1689 921 1288 0 1848
private def b16 : Fin 7 → ℤ := f7 12304 12031 11903 11842 11458 12354 12642
private def b17 : Fin 7 → ℤ := f7 (-15638) (-14631) (-14265) (-13900) (-13705) (-13339) (-12974)
private def b18 : Fin 7 → ℤ := f7 1980 (-245) 2711 2717 3735 566 5271
private def a19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a20 : Fin 7 → ℤ := f7 5 (-1635) 5 0 5 (-1253) (-2666)
private def a21 : Fin 7 → ℤ := f7 30983 30623 30983 30983 30961 30983 30983
private def a22 : Fin 7 → ℤ := f7 (-30988) (-30988) (-30988) (-30988) (-30988) (-30988) (-30988)
private def a23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b19 : Fin 7 → ℤ := f7 (-995) (-489) (-463) (-203) 57 83 418
private def b20 : Fin 7 → ℤ := f7 163 (-634) 449 0 735 1071 1577
private def b21 : Fin 7 → ℤ := f7 (-1154) (-894) (-868) (-532) (-26) 0 260
private def b22 : Fin 7 → ℤ := f7 (-286) (-260) 0 260 286 622 1128
private def b23 : Fin 7 → ℤ := f7 (-1293) (-286) (-260) 0 260 286 (-721)
private def a24 : Fin 7 → ℤ := f7 (-835) (-1130) (-1120) (-1363) (-1354) (-1649) (-1639)
private def a25 : Fin 7 → ℤ := f7 (-3) (-299) (-289) (-532) (-522) (-818) (-808)
private def a26 : Fin 7 → ℤ := f7 (-3615) 701 490 467 256 234 (-81)
private def a27 : Fin 7 → ℤ := f7 314 0 (-22) (-234) (-256) (-467) (-490)
private def a28 : Fin 7 → ℤ := f7 (-476) 467 256 234 22 0 (-1572)
private def b24 : Fin 7 → ℤ := f7 (-3333) (-45) (-27) (-29) (-11) (-14) 4
private def b25 : Fin 7 → ℤ := f7 (-28) (-31) (-13) (-15) 3 0 18
private def b26 : Fin 7 → ℤ := f7 (-3959) (-15) (-19) (-23) (-27) (-31) (-34)
private def b27 : Fin 7 → ℤ := f7 15 11 8 4 0 4 15
private def b28 : Fin 7 → ℤ := f7 4 15 11 8 4 0 (-11)
private def a29 : Fin 7 → ℤ := f7 640 (-403) 877 259 643 8175 13295
private def a30 : Fin 7 → ℤ := f7 0 640 237 625 (-15) 173 221
private def a31 : Fin 7 → ℤ := f7 (-409) (-221) (-861) (-473) (-877) (-237) (-640)
private def b29 : Fin 7 → ℤ := f7 371 227 1465 636 1020 6353 8786
private def b30 : Fin 7 → ℤ := f7 (-1111) (-873) (-925) (-677) (-738) (-180) (-552)
private def b31 : Fin 7 → ℤ := f7 180 (-273) 367 305 (-79) 49 739
private def a32 : Fin 7 → ℤ := f7 36533 36388 36243 36274 36305 36335 36480
private def a33 : Fin 7 → ℤ := f7 323 353 498 529 264 0 (-6639)
private def a34 : Fin 7 → ℤ := f7 (-735) (-704) (-673) (-643) (-498) (-643) (-907)
private def a35 : Fin 7 → ℤ := f7 (-498) (-175) (-31) 0 (-264) (-520) (-665)
private def a36 : Fin 7 → ℤ := f7 634 370 114 (-31) 0 31 175
private def b32 : Fin 7 → ℤ := f7 801 545 401 17 0 (-256) (-456)
private def b33 : Fin 7 → ℤ := f7 1202 946 801 657 401 256 0
private def b34 : Fin 7 → ℤ := f7 (-256) (-512) (-712) (-913) (-4516) (-1369) (-1569)
private def b35 : Fin 7 → ℤ := f7 (-6339) 1057 78 657 401 256 (-6127)
private def b36 : Fin 7 → ℤ := f7 0 (-256) (-401) (-657) (-801) (-1057) (-1202)
private def a37 : Fin 7 → ℤ := f7 718 671 136 89 42 534 0
private def a38 : Fin 7 → ℤ := f7 (-3161) (-3208) (-3743) (-3790) (-3837) (-3345) (-3879)
private def a39 : Fin 7 → ℤ := f7 3303 2872 3208 2674 2351 3119 3072
private def b37 : Fin 7 → ℤ := f7 (-1809) (-1662) (-1954) (-1793) (-1954) (-1437) (-1598)
private def b38 : Fin 7 → ℤ := f7 145 292 14 161 0 518 356
private def b39 : Fin 7 → ℤ := f7 292 131 (-195) 0 (-640) 356 504
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a17 (xIdx s) + b17 (yIdx s)
  | 4 => a33 (xIdx s) + b33 (yIdx s)
  | 5 => a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a19 (xIdx s) + a26 (xIdx s) + b19 (yIdx s) + b26 (yIdx s)
  | 7 => a16 (xIdx s) + b16 (yIdx s)
  | 8 => m0 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 9 => m2 s + a34 (xIdx s) + b34 (yIdx s)
  | 10 => a30 (xIdx s) + b30 (yIdx s)
  | 12 => a37 (xIdx s) + b37 (yIdx s)
  | 13 => m3 s + a20 (xIdx s) + a24 (xIdx s) + b20 (yIdx s) + b24 (yIdx s)
  | 14 => m5 s + a3 (xIdx s) + a11 (xIdx s) + a32 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b32 (yIdx s)
  | 15 => m6 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m8 s
  | 18 => m10 s
  | 21 => m12 s + a29 (xIdx s) + b29 (yIdx s)
  | 22 => m13 s
  | 24 => a35 (xIdx s) + b35 (yIdx s)
  | 25 => a38 (xIdx s) + b38 (yIdx s)
  | 26 => m1 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 27 => m4 s + a18 (xIdx s) + a21 (xIdx s) + a25 (xIdx s) + b18 (yIdx s) + b21 (yIdx s) + b25 (yIdx s)
  | 31 => m7 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => a5 (xIdx s) + a12 (xIdx s) + a31 (xIdx s) + b5 (yIdx s) + b12 (yIdx s) + b31 (yIdx s)
  | 33 => m9 s
  | 34 => a22 (xIdx s) + a27 (xIdx s) + a36 (xIdx s) + b22 (yIdx s) + b27 (yIdx s) + b36 (yIdx s)
  | 37 => m11 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a39 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b39 (yIdx s)
  | 45 => m14 s
  | 48 => a23 (xIdx s) + a28 (xIdx s) + b23 (yIdx s) + b28 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 48 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 27 && s.val == 2))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 92 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ -402 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 64 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 15468 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 94 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 20864 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 128 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 96 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -384 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 : Fin 49, okS s0 = true → m12 s0 - 0 * ((4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 19075 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun s => 32 * s ^ 2), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun s => 25 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 4 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-4), fun _ => 0), (26, a8, 0, fun s => 3 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 6 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 6 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 32 * s ^ 2), (7, a16, 0, fun s => 64 * s ^ 2), (3, a17, 8, fun _ => 0), (27, a18, 0, fun s => 32 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 1 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a19, 0, fun _ => 0), (13, a20, 0, fun _ => 0), (27, a21, 0, fun _ => 0), (34, a22, 0, fun _ => 0), (48, a23, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a24, 6, fun _ => 0), (27, a25, 0, fun s => 1 * s ^ 2), (6, a26, (-6), fun _ => 0), (34, a27, 0, fun _ => 0), (48, a28, 0, fun s => 78 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ -1107 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a29, 4, fun s => 160 * s ^ 2), (10, a30, 0, fun _ => 0), (32, a31, 0, fun s => 160 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 1 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a32, (-8), fun _ => 0), (4, a33, 0, fun _ => 0), (9, a34, 0, fun _ => 0), (24, a35, 0, fun _ => 0), (34, a36, 0, fun s => 64 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 36480 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a37, 0, fun _ => 0), (25, a38, 0, fun _ => 0), (38, a39, 0, fun s => 192 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun s => 32 * s ^ 2), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-4), fun _ => 0), (26, b8, 0, fun s => 3 * s ^ 2), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 5 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 32 * s ^ 2), (7, b16, 2, fun s => 64 * s ^ 2), (3, b17, 10, fun _ => 0), (27, b18, 0, fun s => 32 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 28908 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b19, (-2), fun _ => 0), (13, b20, 0, fun _ => 0), (27, b21, 0, fun _ => 0), (34, b22, 0, fun _ => 0), (48, b23, 0, fun s => 83 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 1066 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b24, (-6), fun _ => 0), (27, b25, 0, fun s => 1 * s ^ 2), (6, b26, 4, fun _ => 0), (34, b27, 0, fun _ => 0), (48, b28, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 18 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b29, 6, fun s => 56 * s ^ 2), (10, b30, 0, fun _ => 0), (32, b31, 0, fun s => 160 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 60 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b32, 0, fun _ => 0), (4, b33, 0, fun _ => 0), (9, b34, 0, fun _ => 0), (24, b35, 0, fun _ => 0), (34, b36, 0, fun s => 64 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b37, 0, fun _ => 0), (25, b38, 0, fun _ => 0), (38, b39, 0, fun s => 192 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ -1144 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 2180016 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1362685 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq23 : q 23 = 48) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_27_2 : q 27 ≠ 2) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 27 && (q i).val == 2)) = true := by
      by_cases hi : i = 27
      · subst hi; have : ((q 27).val == 2) = false := beq_false_of_ne (fun e => hne_27_2 (Fin.ext e)); simp [this]
      · have : (i.val == 27) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; exact hc1
  have hlink : ∀ i : Fin 49, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
    by_cases hk20 : i = 20
    · subst hk20; rw [hq20]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk43 : i = 43
    · subst hk43; rw [hq43]; decide +kernel
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3542701 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 92 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -402 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 15468 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_14 : (m3 (q 13) + m4 (q 27)) - 94 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 20864 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_15 : m5 (q 14) - 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 96 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -384 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m8 (q 16) + m9 (q 33)) - 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m10 (q 18) + m11 (q 37)) - 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : m12 (q 21) - 0 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 19075 := by
    have hb := b2_22_ok (q 21) (hokS 21 (by decide))
    rw [Sx_22, Sy_22, hq43, Xf_41, Yf_41]; linarith
  have h2d_23 : (m13 (q 22) + m14 (q 45)) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (32 * Sx q 6 ^ 2 + 25 * Sx q 3 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList xq sx0 4 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (3 * Sx q 9 ^ 2 + 6 * Sx q 3 ^ 2) ≤ 6 := by
    convert chainVal_zero_le_dpList xq sx1 6 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27)) - (32 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx2 1 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a19 (xq 6) + a20 (xq 13) + a21 (xq 27) + a22 (xq 34) + a23 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a24 (xq 13) + a25 (xq 27) + a26 (xq 6) + a27 (xq 34) + a28 (xq 48)) - (1 * Sx q 14 ^ 2 + 78 * Sx q 7 ^ 2) ≤ -1107 := by
    convert chainVal_zero_le_dpList xq sx4 (-1107) dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq20, hq41, Xf_5, Xf_42]; ring
  have hcx_5 : (a29 (xq 21) + a30 (xq 10) + a31 (xq 32)) - (160 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx5 1 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_22, Sx_11, hq43, Xf_41]; ring
  have hcx_6 : (a32 (xq 14) + a33 (xq 4) + a34 (xq 9) + a35 (xq 24) + a36 (xq 34)) - (64 * Sx q 5 ^ 2) ≤ 36480 := by
    convert chainVal_zero_le_dpList xq sx6 36480 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_7 : (a37 (xq 12) + a38 (xq 25) + a39 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx7 0 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (32 * Sy q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (3 * Sy q 9 ^ 2) ≤ 5 := by
    convert chainVal_zero_le_dpList yq sy1 5 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, hq44, Yf_43, Yf_6, Yf_7]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27)) - (32 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2) ≤ 28908 := by
    convert chainVal_zero_le_dpList yq sy2 28908 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b19 (yq 6) + b20 (yq 13) + b21 (yq 27) + b22 (yq 34) + b23 (yq 48)) - (83 * Sy q 7 ^ 2) ≤ 1066 := by
    convert chainVal_zero_le_dpList yq sy3 1066 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq41, Yf_5, Yf_42]; ring
  have hcy_4 : (b24 (yq 13) + b25 (yq 27) + b26 (yq 6) + b27 (yq 34) + b28 (yq 48)) - (1 * Sy q 14 ^ 2) ≤ 18 := by
    convert chainVal_zero_le_dpList yq sy4 18 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_14, hq41, Yf_42]; ring
  have hcy_5 : (b29 (yq 21) + b30 (yq 10) + b31 (yq 32)) - (56 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2) ≤ 60 := by
    convert chainVal_zero_le_dpList yq sy5 60 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_22, Sy_11, hq43, Yf_41]; ring
  have hcy_6 : (b32 (yq 14) + b33 (yq 4) + b34 (yq 9) + b35 (yq 24) + b36 (yq 34)) - (64 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_7 : (b37 (yq 12) + b38 (yq 25) + b39 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ -1144 := by
    convert chainVal_zero_le_dpList yq sy7 (-1144) dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_21 : 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) = 48 := by
    rw [Sx_21, Sy_21, hq20, hq41, Xf_5, Xf_42, Yf_5, Yf_42]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 13) + m4 (q 27)) + (m5 (q 14)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 16) + m9 (q 33)) + (m10 (q 18) + m11 (q 37)) + (m12 (q 21)) + (m13 (q 22) + m14 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27)) + (a19 (xq 6) + a20 (xq 13) + a21 (xq 27) + a22 (xq 34) + a23 (xq 48)) + (a24 (xq 13) + a25 (xq 27) + a26 (xq 6) + a27 (xq 34) + a28 (xq 48)) + (a29 (xq 21) + a30 (xq 10) + a31 (xq 32)) + (a32 (xq 14) + a33 (xq 4) + a34 (xq 9) + a35 (xq 24) + a36 (xq 34)) + (a37 (xq 12) + a38 (xq 25) + a39 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27)) + (b19 (yq 6) + b20 (yq 13) + b21 (yq 27) + b22 (yq 34) + b23 (yq 48)) + (b24 (yq 13) + b25 (yq 27) + b26 (yq 6) + b27 (yq 34) + b28 (yq 48)) + (b29 (yq 21) + b30 (yq 10) + b31 (yq 32)) + (b32 (yq 14) + b33 (yq 4) + b34 (yq 9) + b35 (yq 24) + b36 (yq 34)) + (b37 (yq 12) + b38 (yq 25) + b39 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a33 (xq 4) + b33 (yq 4)) + (a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a19 (xq 6) + a26 (xq 6) + b19 (yq 6) + b26 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m0 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m2 (q 9) + a34 (xq 9) + b34 (yq 9)) + (a30 (xq 10) + b30 (yq 10)) + 0 + (a37 (xq 12) + b37 (yq 12)) + (m3 (q 13) + a20 (xq 13) + a24 (xq 13) + b20 (yq 13) + b24 (yq 13)) + (m5 (q 14) + a3 (xq 14) + a11 (xq 14) + a32 (xq 14) + b3 (yq 14) + b11 (yq 14) + b32 (yq 14)) + (m6 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m8 (q 16)) + 0 + (m10 (q 18)) + 0 + 0 + (m12 (q 21) + a29 (xq 21) + b29 (yq 21)) + (m13 (q 22)) + 0 + (a35 (xq 24) + b35 (yq 24)) + (a38 (xq 25) + b38 (yq 25)) + (m1 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + (m4 (q 27) + a18 (xq 27) + a21 (xq 27) + a25 (xq 27) + b18 (yq 27) + b21 (yq 27) + b25 (yq 27)) + 0 + 0 + 0 + (m7 (q 31) + a15 (xq 31) + b15 (yq 31)) + (a5 (xq 32) + a12 (xq 32) + a31 (xq 32) + b5 (yq 32) + b12 (yq 32) + b31 (yq 32)) + (m9 (q 33)) + (a22 (xq 34) + a27 (xq 34) + a36 (xq 34) + b22 (yq 34) + b27 (yq 34) + b36 (yq 34)) + 0 + 0 + (m11 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a39 (xq 38) + b6 (yq 38) + b13 (yq 38) + b39 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m14 (q 45)) + 0 + 0 + (a23 (xq 48) + a28 (xq 48) + b23 (yq 48) + b28 (yq 48)) = _; abel
  have hbud : (92 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 94 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 96 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 0 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 32 * Sx q 6 ^ 2 + 25 * Sx q 3 ^ 2 + 3 * Sx q 9 ^ 2 + 6 * Sx q 3 ^ 2 + 32 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2 + 1 * Sx q 14 ^ 2 + 78 * Sx q 7 ^ 2 + 160 * Sx q 22 ^ 2 + 160 * Sx q 11 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 32 * Sy q 6 ^ 2 + 3 * Sy q 9 ^ 2 + 32 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2 + 83 * Sy q 7 ^ 2 + 1 * Sy q 14 ^ 2 + 56 * Sy q 22 ^ 2 + 160 * Sy q 11 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 1408 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14), sq_nonneg (Sy q 22)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L1

namespace L2
private def U : Fin 49 → ℤ := f49 (f7 (-9237) (-7701) 1 1 0 1 0) (f7 0 0 0 (-6094) 66976 0 1) (f7 1 0 (-9918) 67808 (-6800) 68640 61152) (f7 0 (-6420) 115776 (-6933) 672 (-4816) 1) (f7 (-9237) 81952 (-9237) 7704 828 (-1355) (-10044)) (f7 116928 (-9237) (-3193) (-1009) 78624 (-9237) 118080) (f7 (-9237) 50240 71136 (-683) (-9237) 129600 0)
private def V : Fin 49 → ℤ := f49 (f7 0 0 38472 34443 38337 0 0) (f7 0 30831 20633 17557 20464 30676 0) (f7 0 20633 12373 10805 12373 20401 38140) (f7 34639 17721 10805 9237 10805 17553 34636) (f7 38575 20633 12373 10805 12373 20401 38140) (f7 0 30831 20569 17557 20401 30654 52028) (f7 0 0 38637 34758 38697 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 (-1780) (-2152) (-2276) 0 0) (f7 0 (-2276) (-2400) (-2524) (-2648) (-2524) 0) (f7 0 (-2648) (-2772) (-2896) (-2772) (-2648) (-2772)) (f7 (-2400) (-3542) (-2896) (-3020) (-2896) (-2772) (-2896)) (f7 (-2276) (-2648) (-2772) (-2896) (-2772) (-2648) (-2772)) (f7 0 (-2524) (-2648) (-2772) (-2648) (-2524) (-2648)) (f7 0 0 (-2772) (-2648) (-2524) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 1876 2857 2733 0 0) (f7 0 2981 2857 2485 2247 2485 0) (f7 0 2609 0 2361 2237 2361 2485) (f7 2857 2485 (-1959) 2237 2361 2485 2361) (f7 2981 2609 2485 2361 41 2609 2485) (f7 0 2733 2609 1842 2609 2733 2609) (f7 0 0 2485 2361 2485 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 3712 4352 5248 0 0) (f7 0 2176 2560 3200 4096 5248 0) (f7 0 1280 1664 2304 3200 4352 5760) (f7 512 640 1024 1664 2560 3712 5120) (f7 128 256 640 1280 2176 3328 4736) (f7 0 128 512 1152 2048 3200 4608) (f7 0 0 640 1280 2176 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 10609 10418 10609 0 0) (f7 0 11008 10435 10243 10435 10609 0) (f7 0 11199 2652 0 10243 10435 10626) (f7 12728 11772 11199 10626 390 10243 10435) (f7 13683 12728 11772 11199 10626 8112 10626) (f7 0 13683 12728 11772 7638 11008 11199) (f7 0 0 13683 12728 12154 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 191 0 191 0 0) (f7 0 573 0 (-191) 0 191 0) (f7 0 764 (-12893) 0 (-13797) (-4298) 191) (f7 2293 1338 764 (-18424) 16 (-5128) 16) (f7 3249 (-3976) 1354 (-16297) 207 16 207) (f7 0 3265 (-6612) 1354 781 590 781) (f7 0 0 436 2310 1736 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 12800 12544 12800 0 0) (f7 0 10240 9472 9216 9472 10240 0) (f7 0 7424 6656 6400 6656 7424 8704) (f7 6400 5120 4352 4096 4352 5120 6400) (f7 4608 3328 2560 2304 2560 3328 4608) (f7 0 2048 1280 1024 1280 2048 3328) (f7 0 0 512 256 512 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 2723 2496 1872 0 0) (f7 0 1891 1267 (-6220) 832 624 0) (f7 0 (-3671) 227 19 (-10985) 0 208) (f7 1267 227 (-13189) (-605) (-397) (-6037) 0) (f7 1059 (-3671) (-11045) (-13564) (-10985) 0 208) (f7 0 227 (-397) (-605) (-397) (-1330) 416) (f7 0 0 (-189) (-397) (-189) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 3120 2893 2269 0 0) (f7 0 2288 1664 1456 1229 1021 0) (f7 0 1248 624 (-13580) (-10588) 397 605) (f7 1664 624 (-13544) (-16476) 0 (-6392) 397) (f7 1456 (-4908) (-208) (-13580) (-208) 397 605) (f7 0 (-1011) 0 (-208) 0 208 813) (f7 0 0 208 0 208 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 (-2634) (-1197) (-2499) 0 0) (f7 0 2419 2245 2757 2414 (-21) 0) (f7 0 2245 2757 3269 2926 2477 1965) (f7 2245 2757 3269 2761 1706 2925 2413) (f7 1733 2245 2757 1706 2730 2477 2925) (f7 0 2440 2309 2761 2477 0 (-8414)) (f7 0 0 (-2798) (-1512) 2989 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 (-2989) (-2477) (-3381) 0 0) (f7 0 (-1965) (-2477) (-2761) (-2309) (-2440) 0) (f7 0 (-2477) (-4297) (-2249) (-4297) (-2245) (-1733)) (f7 (-2413) (-2925) (-6089) (-2757) (-3269) (-2757) (-3040)) (f7 (-1965) (-2477) (-2926) (-3269) (-2757) (-2245) (-1733)) (f7 0 (-1965) (-2414) (-2757) (-2245) (-2419) (-1907)) (f7 0 0 (-1902) (-2245) (-3741) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 (-4472) (-452) 124 0 0) (f7 0 (-443) (-232) 124 (-64) (-576) 0) (f7 0 (-232) 344 700 502 0 502) (f7 51 (-40) 444 0 (-74) 502 (-74)) (f7 (-525) (-232) (-132) 0 0 0 502) (f7 0 (-421) (-169) 407 0 (-576) 0) (f7 0 0 0 (-169) (-576) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 576 169 (-264) 0 0) (f7 0 576 0 (-407) 169 421 0) (f7 0 0 (-2204) (-4124) 132 232 525) (f7 74 (-576) 74 (-6044) (-4124) (-408) (-51)) (f7 (-502) 0 (-502) (-4124) (-2204) 232 525) (f7 0 576 64 (-124) 232 443 (-3491)) (f7 0 0 (-124) 452 (-624) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 13268 11028 9428 0 0) (f7 0 13908 11028 8788 7188 6228 0) (f7 0 12308 9428 7188 5588 4628 4308) (f7 14868 11348 8468 6228 4628 3668 3348) (f7 14548 11028 8148 5908 4308 3348 3028) (f7 0 11348 8468 6228 4628 3668 3348) (f7 0 0 9428 7188 5588 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 (-2292) 378 (-2156) 0 0) (f7 0 16 723 1082 836 196 0) (f7 0 720 0 2244 0 900 (-1959)) (f7 256 960 0 2948 (-1408) 964 260) (f7 16 720 0 (-1408) 1604 900 (-1959)) (f7 0 40 744 768 900 0 0) (f7 0 0 40 64 (-2516) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 (-196) (-64) (-40) 0 0) (f7 0 (-196) (-900) (-1897) (-744) (-40) 0) (f7 0 (-900) (-4201) (-6377) (-4201) (-997) (-16)) (f7 (-260) (-2062) (-6377) (-8553) (-2244) (-1893) (-256)) (f7 (-196) (-900) (-4201) (-6377) (-1540) (-997) (-16)) (f7 0 (-196) (-836) (-1540) (-836) (-19) 688) (f7 0 0 (-513) (-378) (-573) 0 0)
private def a0 : Fin 7 → ℤ := f7 0 43 256 (-113) 335 66 1615
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-689)
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 0 0 (-74) 0 (-116) 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 1669 1079 617 284 78 0 50
private def b1 : Fin 7 → ℤ := f7 83 69 55 41 28 14 0
private def b2 : Fin 7 → ℤ := f7 (-10) 69 (-150) 41 (-44) 14 0
private def b3 : Fin 7 → ℤ := f7 55 41 28 (-205) 0 (-14) (-28)
private def b4 : Fin 7 → ℤ := f7 (-41) (-55) (-69) (-83) (-97) (-110) (-124)
private def b5 : Fin 7 → ℤ := f7 0 (-14) (-28) (-41) (-55) (-69) (-83)
private def b6 : Fin 7 → ℤ := f7 83 69 55 41 28 14 0
private def a7 : Fin 7 → ℤ := f7 162 (-21) (-120) (-80) (-40) 0 (-183)
private def a8 : Fin 7 → ℤ := f7 366 183 0 (-99) (-59) (-19) 21
private def a9 : Fin 7 → ℤ := f7 (-10818) (-6891) (-6860) (-6859) (-6860) (-6891) (-6890)
private def a10 : Fin 7 → ℤ := f7 0 (-31) (-31) (-31) (-39) (-33) (-50)
private def a11 : Fin 7 → ℤ := f7 6967 6957 6947 6946 6947 6947 6968
private def a12 : Fin 7 → ℤ := f7 (-132) (-163) (-163) (-163) (-142) (-141) (-172)
private def a13 : Fin 7 → ℤ := f7 132 101 71 101 102 123 31
private def b7 : Fin 7 → ℤ := f7 (-181) 40 (-11) 0 51 272 308
private def b8 : Fin 7 → ℤ := f7 (-478) (-257) (-308) (-272) (-221) 0 11
private def b9 : Fin 7 → ℤ := f7 (-4535) (-373) (-356) (-339) (-356) (-339) (-356)
private def b10 : Fin 7 → ℤ := f7 272 289 272 121 305 289 305
private def b11 : Fin 7 → ℤ := f7 (-34) (-17) 0 (-17) 0 (-17) 0
private def b12 : Fin 7 → ℤ := f7 (-17) 0 (-17) 0 (-17) 0 17
private def b13 : Fin 7 → ℤ := f7 17 0 17 34 17 34 17
private def a14 : Fin 7 → ℤ := f7 176 0 176 (-752) 176 0 176
private def a15 : Fin 7 → ℤ := f7 (-128) (-2280) (-128) (-304) (-128) (-304) (-128)
private def a16 : Fin 7 → ℤ := f7 2226 1906 1842 1906 1842 1906 1912
private def a17 : Fin 7 → ℤ := f7 (-4945) (-4881) (-4817) (-4817) (-4817) (-4753) (-6562)
private def a18 : Fin 7 → ℤ := f7 2911 2975 2975 1172 2497 3103 3103
private def b14 : Fin 7 → ℤ := f7 6606 6062 7777 7223 7716 7796 7876
private def b15 : Fin 7 → ℤ := f7 (-180) (-100) (-20) (-160) (-80) 0 80
private def b16 : Fin 7 → ℤ := f7 (-1697) (-1761) (-1828) (-1821) (-1629) (-1486) (-1262)
private def b17 : Fin 7 → ℤ := f7 (-401) (-296) (-232) (-260) (-64) (-64) 0
private def b18 : Fin 7 → ℤ := f7 256 (-975) 1024 943 1792 (-745) 2057
private def a19 : Fin 7 → ℤ := f7 (-9562) (-7235) (-7235) (-7235) (-7235) (-7235) (-7235)
private def a20 : Fin 7 → ℤ := f7 0 0 0 (-566) (-9) (-395) (-395)
private def a21 : Fin 7 → ℤ := f7 7095 7095 6782 7235 7235 7235 7235
private def a22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b19 : Fin 7 → ℤ := f7 (-1148) 1117 1117 1117 1117 1117 1117
private def b20 : Fin 7 → ℤ := f7 0 (-1184) 0 (-81) 0 (-937) 0
private def b21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b22 : Fin 7 → ℤ := f7 5909 5909 5909 5909 5909 5909 5909
private def b23 : Fin 7 → ℤ := f7 (-5909) (-5909) (-5909) (-5909) (-5909) (-5909) (-5909)
private def a24 : Fin 7 → ℤ := f7 (-4) 1 5 10 14 19 (-1514)
private def a25 : Fin 7 → ℤ := f7 (-5) 0 5 9 14 18 23
private def a26 : Fin 7 → ℤ := f7 (-11) (-11) (-11) (-11) (-11) (-11) (-2652)
private def a27 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a28 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b24 : Fin 7 → ℤ := f7 (-6690) (-6608) (-6518) (-6473) (-6382) (-6301) (-6211)
private def b25 : Fin 7 → ℤ := f7 (-389) (-307) (-217) (-172) (-81) 0 90
private def b26 : Fin 7 → ℤ := f7 (-37) 56 120 221 288 288 (-2299)
private def b27 : Fin 7 → ℤ := f7 (-228) (-161) (-93) 0 72 164 236
private def b28 : Fin 7 → ℤ := f7 (-443) (-164) (-93) 0 68 68 (-211)
private def a29 : Fin 7 → ℤ := f7 (-320) (-2856) (-208) 0 (-2469) (-274) (-594)
private def a30 : Fin 7 → ℤ := f7 (-274) (-594) (-386) (-322) (-274) (-594) (-3555)
private def a31 : Fin 7 → ℤ := f7 594 274 320 0 48 112 320
private def b29 : Fin 7 → ℤ := f7 (-1031) (-760) (-4910) (-3048) (-320) 0 320
private def b30 : Fin 7 → ℤ := f7 (-232) 88 359 524 528 320 0
private def b31 : Fin 7 → ℤ := f7 (-320) (-640) (-848) (-844) (-835) (-408) (-88)
private def a32 : Fin 7 → ℤ := f7 (-1313) (-1313) (-1313) (-1185) (-1185) (-3046) (-1057)
private def a33 : Fin 7 → ℤ := f7 1057 1185 1057 1185 1057 1185 1057
private def a34 : Fin 7 → ℤ := f7 (-3584) (-3456) (-3456) (-3456) (-3328) (-3456) (-3328)
private def a35 : Fin 7 → ℤ := f7 0 128 0 128 0 128 0
private def a36 : Fin 7 → ℤ := f7 3200 3051 3200 3072 3200 3072 3200
private def b32 : Fin 7 → ℤ := f7 (-132) (-709) 33 (-95) 0 (-477) (-573)
private def b33 : Fin 7 → ℤ := f7 (-7957) (-8026) (-7989) (-7861) (-7986) (-7858) (-8334)
private def b34 : Fin 7 → ℤ := f7 4625 4497 4051 3290 2455 1602 452
private def b35 : Fin 7 → ℤ := f7 0 128 0 128 4 132 (-3351)
private def b36 : Fin 7 → ℤ := f7 3229 2927 3196 3068 3167 2757 3200
private def a37 : Fin 7 → ℤ := f7 3453 3601 3421 3461 3391 3601 0
private def a38 : Fin 7 → ℤ := f7 (-3570) (-3421) (-3632) (-3561) (-3632) (-3421) (-3601)
private def a39 : Fin 7 → ℤ := f7 31 (-40) 0 (-180) (-31) (-40) (-182)
private def b37 : Fin 7 → ℤ := f7 (-10476) (-10302) (-10323) (-10278) (-10323) (-10125) (-10170)
private def b38 : Fin 7 → ℤ := f7 (-351) (-177) (-198) (-153) (-198) 0 (-45)
private def b39 : Fin 7 → ℤ := f7 45 0 (-107) 24 (-94) 177 222
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a17 (xIdx s) + b17 (yIdx s)
  | 4 => a33 (xIdx s) + b33 (yIdx s)
  | 5 => a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a19 (xIdx s) + a26 (xIdx s) + b19 (yIdx s) + b26 (yIdx s)
  | 7 => a16 (xIdx s) + b16 (yIdx s)
  | 8 => m0 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 9 => m2 s + a34 (xIdx s) + b34 (yIdx s)
  | 10 => a30 (xIdx s) + b30 (yIdx s)
  | 12 => a37 (xIdx s) + b37 (yIdx s)
  | 13 => m3 s + a20 (xIdx s) + a24 (xIdx s) + b20 (yIdx s) + b24 (yIdx s)
  | 14 => m5 s + a3 (xIdx s) + a11 (xIdx s) + a32 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b32 (yIdx s)
  | 15 => m6 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m8 s
  | 18 => m10 s
  | 21 => m12 s + a29 (xIdx s) + b29 (yIdx s)
  | 22 => m13 s
  | 24 => a35 (xIdx s) + b35 (yIdx s)
  | 25 => a38 (xIdx s) + b38 (yIdx s)
  | 26 => m1 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 27 => m4 s + a18 (xIdx s) + a21 (xIdx s) + a25 (xIdx s) + b18 (yIdx s) + b21 (yIdx s) + b25 (yIdx s)
  | 31 => m7 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => a5 (xIdx s) + a12 (xIdx s) + a31 (xIdx s) + b5 (yIdx s) + b12 (yIdx s) + b31 (yIdx s)
  | 33 => m9 s
  | 34 => a22 (xIdx s) + a27 (xIdx s) + a36 (xIdx s) + b22 (yIdx s) + b27 (yIdx s) + b36 (yIdx s)
  | 37 => m11 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a39 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b39 (yIdx s)
  | 45 => m14 s
  | 48 => a23 (xIdx s) + a28 (xIdx s) + b23 (yIdx s) + b28 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 48 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 14 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 21 && s.val == 34)) && (!(i.val == 27 && s.val == 2))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 31 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ -287 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 32 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 47 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 10491 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 64 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 52 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_22_ok : ∀ s0 : Fin 49, okS s0 = true → m12 s0 - 80 * ((-2 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ 3028 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun s => 16 * s ^ 2), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-4), fun _ => 0), (26, a8, 0, fun s => 16 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 7 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 16 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 12 * s ^ 2), (7, a16, 0, fun s => 32 * s ^ 2), (3, a17, 2, fun _ => 0), (27, a18, 0, fun s => 16 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 0 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a19, 0, fun _ => 0), (13, a20, 0, fun _ => 0), (27, a21, 0, fun _ => 0), (34, a22, 0, fun _ => 0), (48, a23, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a24, 6, fun _ => 0), (27, a25, 0, fun _ => 0), (6, a26, (-6), fun _ => 0), (34, a27, 0, fun _ => 0), (48, a28, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 31 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, a29, (-2), fun _ => 0), (10, a30, 0, fun _ => 0), (32, a31, 0, fun s => 80 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -274 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a32, (-8), fun _ => 0), (4, a33, 0, fun _ => 0), (9, a34, 0, fun _ => 0), (24, a35, 0, fun _ => 0), (34, a36, 0, fun s => 32 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 0 := by decide +kernel
private def sx7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a37, 0, fun _ => 0), (25, a38, 0, fun _ => 0), (38, a39, 0, fun s => 96 * s ^ 2)]
private lemma dpX_7_ok : getL (dpList sx7 0 1) 0 ≤ 1 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun s => 16 * s ^ 2), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun s => 3 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 4 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-4), fun _ => 0), (26, b8, 0, fun s => 16 * s ^ 2), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 4 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 1 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 12 * s ^ 2), (7, b16, 2, fun s => 32 * s ^ 2), (3, b17, (-2), fun _ => 0), (27, b18, 0, fun s => 16 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 7749 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b19, (-2), fun _ => 0), (13, b20, 0, fun _ => 0), (27, b21, 0, fun _ => 0), (34, b22, 0, fun _ => 0), (48, b23, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 1117 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b24, (-6), fun _ => 0), (27, b25, 0, fun _ => 0), (6, b26, 4, fun _ => 0), (34, b27, 0, fun _ => 0), (48, b28, 0, fun s => 23 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -6278 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(21, b29, (-6), fun _ => 0), (10, b30, 0, fun _ => 0), (32, b31, 0, fun s => 80 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 0 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b32, 0, fun _ => 0), (4, b33, 0, fun _ => 0), (9, b34, 0, fun _ => 0), (24, b35, 0, fun _ => 0), (34, b36, 0, fun s => 32 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private def sy7 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b37, 0, fun _ => 0), (25, b38, 0, fun _ => 0), (38, b39, 0, fun s => 96 * s ^ 2)]
private lemma dpY_7_ok : getL (dpList sy7 0 1) 0 ≤ -10278 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 906497 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 918966 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq23 : q 23 = 48) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 14) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_21_34 : q 21 ≠ 34) (hne_27_2 : q 27 ≠ 2) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 21 && (q i).val == 34)) = true := by
      by_cases hi : i = 21
      · subst hi; have : ((q 21).val == 34) = false := beq_false_of_ne (fun e => hne_21_34 (Fin.ext e)); simp [this]
      · have : (i.val == 21) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 27 && (q i).val == 2)) = true := by
      by_cases hi : i = 27
      · subst hi; have : ((q 27).val == 2) = false := beq_false_of_ne (fun e => hne_27_2 (Fin.ext e)); simp [this]
      · have : (i.val == 27) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, Bool.and_true]
  have hlink : ∀ i : Fin 49, 8 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
    by_cases hk20 : i = 20
    · subst hk20; rw [hq20]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk43 : i = 43
    · subst hk43; rw [hq43]; decide +kernel
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1825463 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 31 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -287 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_14 : (m3 (q 13) + m4 (q 27)) - 47 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 10491 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_15 : m5 (q 14) - 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 52 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 0 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m8 (q 16) + m9 (q 33)) - 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m10 (q 18) + m11 (q 37)) - 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_22 : m12 (q 21) - 80 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) ≤ 3028 := by
    have hb := b2_22_ok (q 21) (hokS 21 (by decide))
    rw [Sx_22, Sy_22, hq43, Xf_14, Yf_14]; linarith
  have h2d_23 : (m13 (q 22) + m14 (q 45)) - 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (16 * Sx q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (16 * Sx q 9 ^ 2 + 7 * Sx q 3 ^ 2) ≤ 16 := by
    convert chainVal_zero_le_dpList xq sx1 16 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27)) - (12 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_6, Xf_1, Xf_14, Xf_0]; ring
  have hcx_3 : (a19 (xq 6) + a20 (xq 13) + a21 (xq 27) + a22 (xq 34) + a23 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a24 (xq 13) + a25 (xq 27) + a26 (xq 6) + a27 (xq 34) + a28 (xq 48)) - (0) ≤ 31 := by
    convert chainVal_zero_le_dpList xq sx4 31 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a29 (xq 21) + a30 (xq 10) + a31 (xq 32)) - (80 * Sx q 11 ^ 2) ≤ -274 := by
    convert chainVal_zero_le_dpList xq sx5 (-274) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_11, hq43, Xf_14]; ring
  have hcx_6 : (a32 (xq 14) + a33 (xq 4) + a34 (xq 9) + a35 (xq 24) + a36 (xq 34)) - (32 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx6 0 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_7 : (a37 (xq 12) + a38 (xq 25) + a39 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx7 1 dpX_7_ok using 1
    simp only [sx7, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (16 * Sy q 6 ^ 2 + 3 * Sy q 3 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList yq sy0 4 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (16 * Sy q 9 ^ 2 + 4 * Sy q 3 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy1 1 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27)) - (12 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2) ≤ 7749 := by
    convert chainVal_zero_le_dpList yq sy2 7749 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_6, Yf_1, Yf_14, Yf_0]; ring
  have hcy_3 : (b19 (yq 6) + b20 (yq 13) + b21 (yq 27) + b22 (yq 34) + b23 (yq 48)) - (0) ≤ 1117 := by
    convert chainVal_zero_le_dpList yq sy3 1117 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b24 (yq 13) + b25 (yq 27) + b26 (yq 6) + b27 (yq 34) + b28 (yq 48)) - (23 * Sy q 7 ^ 2) ≤ -6278 := by
    convert chainVal_zero_le_dpList yq sy4 (-6278) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq41, Yf_5, Yf_42]; ring
  have hcy_5 : (b29 (yq 21) + b30 (yq 10) + b31 (yq 32)) - (80 * Sy q 11 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy5 0 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_11, hq43, Yf_14]; ring
  have hcy_6 : (b32 (yq 14) + b33 (yq 4) + b34 (yq 9) + b35 (yq 24) + b36 (yq 34)) - (32 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_7 : (b37 (yq 12) + b38 (yq 25) + b39 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ -10278 := by
    convert chainVal_zero_le_dpList yq sy7 (-10278) dpY_7_ok using 1
    simp only [sy7, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_21 : 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) = 48 := by
    rw [Sx_21, Sy_21, hq20, hq41, Xf_5, Xf_42, Yf_5, Yf_42]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 13) + m4 (q 27)) + (m5 (q 14)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 16) + m9 (q 33)) + (m10 (q 18) + m11 (q 37)) + (m12 (q 21)) + (m13 (q 22) + m14 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27)) + (a19 (xq 6) + a20 (xq 13) + a21 (xq 27) + a22 (xq 34) + a23 (xq 48)) + (a24 (xq 13) + a25 (xq 27) + a26 (xq 6) + a27 (xq 34) + a28 (xq 48)) + (a29 (xq 21) + a30 (xq 10) + a31 (xq 32)) + (a32 (xq 14) + a33 (xq 4) + a34 (xq 9) + a35 (xq 24) + a36 (xq 34)) + (a37 (xq 12) + a38 (xq 25) + a39 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27)) + (b19 (yq 6) + b20 (yq 13) + b21 (yq 27) + b22 (yq 34) + b23 (yq 48)) + (b24 (yq 13) + b25 (yq 27) + b26 (yq 6) + b27 (yq 34) + b28 (yq 48)) + (b29 (yq 21) + b30 (yq 10) + b31 (yq 32)) + (b32 (yq 14) + b33 (yq 4) + b34 (yq 9) + b35 (yq 24) + b36 (yq 34)) + (b37 (yq 12) + b38 (yq 25) + b39 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a33 (xq 4) + b33 (yq 4)) + (a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a19 (xq 6) + a26 (xq 6) + b19 (yq 6) + b26 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m0 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m2 (q 9) + a34 (xq 9) + b34 (yq 9)) + (a30 (xq 10) + b30 (yq 10)) + 0 + (a37 (xq 12) + b37 (yq 12)) + (m3 (q 13) + a20 (xq 13) + a24 (xq 13) + b20 (yq 13) + b24 (yq 13)) + (m5 (q 14) + a3 (xq 14) + a11 (xq 14) + a32 (xq 14) + b3 (yq 14) + b11 (yq 14) + b32 (yq 14)) + (m6 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m8 (q 16)) + 0 + (m10 (q 18)) + 0 + 0 + (m12 (q 21) + a29 (xq 21) + b29 (yq 21)) + (m13 (q 22)) + 0 + (a35 (xq 24) + b35 (yq 24)) + (a38 (xq 25) + b38 (yq 25)) + (m1 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + (m4 (q 27) + a18 (xq 27) + a21 (xq 27) + a25 (xq 27) + b18 (yq 27) + b21 (yq 27) + b25 (yq 27)) + 0 + 0 + 0 + (m7 (q 31) + a15 (xq 31) + b15 (yq 31)) + (a5 (xq 32) + a12 (xq 32) + a31 (xq 32) + b5 (yq 32) + b12 (yq 32) + b31 (yq 32)) + (m9 (q 33)) + (a22 (xq 34) + a27 (xq 34) + a36 (xq 34) + b22 (yq 34) + b27 (yq 34) + b36 (yq 34)) + 0 + 0 + (m11 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a39 (xq 38) + b6 (yq 38) + b13 (yq 38) + b39 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m14 (q 45)) + 0 + 0 + (a23 (xq 48) + a28 (xq 48) + b23 (yq 48) + b28 (yq 48)) = _; abel
  have hbud : (31 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 32 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 47 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 52 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 80 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 16 * Sx q 6 ^ 2 + 16 * Sx q 9 ^ 2 + 7 * Sx q 3 ^ 2 + 12 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2 + 80 * Sx q 11 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 16 * Sy q 6 ^ 2 + 3 * Sy q 3 ^ 2 + 16 * Sy q 9 ^ 2 + 4 * Sy q 3 ^ 2 + 12 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2 + 23 * Sy q 7 ^ 2 + 80 * Sy q 11 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 704 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 14), sq_nonneg (Sy q 14)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_22, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcx_7, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6, hcy_7]
end L2

namespace L3
private def U : Fin 49 → ℤ := f49 (f7 (-2388) (-2004) (-1920) (-1329) (-3281) 0 0) (f7 0 1 0 (-1741) 16744 1 1) (f7 0 0 (-1951) 16952 (-1843) 17160 15288) (f7 10640 (-1231) 28944 0 0 1 1) (f7 (-2388) 20488 (-2388) 1991 36 (-1021) 3210) (f7 29232 (-2388) (-809) 1 19656 (-2388) 29520) (f7 (-2388) 12560 17784 (-706) (-2388) 32400 (-1582))
private def V : Fin 49 → ℤ := f49 (f7 0 0 9636 8688 9636 0 0) (f7 0 7751 5192 4450 5169 7728 0) (f7 0 5194 3172 2780 3172 5172 9698) (f7 8680 4465 2780 2388 2780 4502 8730) (f7 9711 5241 3172 2780 3172 5219 0) (f7 0 7801 5244 4490 5221 7778 12996) (f7 0 0 9804 8794 9836 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 144 64 16 0 0) (f7 0 272 160 80 32 16 0) (f7 0 320 208 128 80 64 80) (f7 544 400 288 208 160 144 160) (f7 656 512 400 320 272 256 0) (f7 0 656 544 464 416 400 416) (f7 0 0 720 640 592 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 48 40 32 0 0) (f7 0 32 8 0 8 16 0) (f7 0 8 (-16) (-24) (-16) 8 0) (f7 24 (-151) (-24) (-1611) (-24) 0 8) (f7 0 (-24) (-32) (-40) (-542) (-8) 0) (f7 0 (-32) (-40) (-32) (-24) 0 (-8)) (f7 0 0 (-32) (-24) (-32) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 40 32 24 0 0) (f7 0 8 0 (-277) 0 (-8) 0) (f7 0 (-16) (-24) (-32) (-702) (-16) (-8)) (f7 0 (-24) (-32) (-1619) (-32) (-8) 0) (f7 (-8) (-32) (-40) (-32) (-671) 0 0) (f7 0 (-40) (-48) (-40) (-32) (-8) (-32)) (f7 0 0 (-40) (-48) (-40) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 928 1088 1312 0 0) (f7 0 544 640 800 1024 1312 0) (f7 0 320 416 576 800 1088 1440) (f7 128 160 256 416 640 928 1280) (f7 32 64 160 320 544 832 0) (f7 0 32 128 288 512 800 1152) (f7 0 0 160 320 544 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 30 69 (-775) 0 0) (f7 0 30 110 149 132 (-291) 0) (f7 0 110 149 69 52 132 0) (f7 44 124 69 149 69 88 8) (f7 (-850) 73 (-7) 69 2 82 0) (f7 0 (-7) 57 99 80 2 82) (f7 0 0 0 19 0 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 (-19) 0 0 0) (f7 0 (-2) (-80) (-99) (-57) 7 0) (f7 0 (-82) (-2) (-69) 7 (-73) 7) (f7 (-8) (-88) (-1838) 11 (-69) (-124) (-44)) (f7 (-52) (-411) (-52) (-69) (-149) (-110) 0) (f7 0 (-52) (-132) (-149) (-377) (-30) 50) (f7 0 0 (-52) (-69) (-30) 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 828 780 828 0 0) (f7 0 924 780 732 780 828 0) (f7 0 972 (-1173) (-1778) (-1173) 0 790) (f7 1356 1116 (-1797) (-2402) 742 694 742) (f7 1596 1356 1116 (-1730) (-1126) 0 0) (f7 0 1596 1318 1078 934 836 934) (f7 0 0 1558 1219 1174 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 37 (-11) 37 0 0) (f7 0 133 (-1678) (-59) (-48) 0 0) (f7 0 181 (-3454) (-48) (-96) (-48) 0) (f7 565 325 (-4078) 0 (-4118) (-96) (-48)) (f7 805 (-898) 288 (-3844) 0 (-48) 0) (f7 0 229 (-1585) 288 144 96 144) (f7 0 0 150 528 78 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 3200 3136 3200 0 0) (f7 0 2560 2368 2304 2368 2560 0) (f7 0 1856 1664 1600 1664 1856 2176) (f7 1600 1280 1088 1024 1088 1280 1600) (f7 1152 832 640 576 640 832 0) (f7 0 512 320 256 320 512 832) (f7 0 0 128 64 128 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 314 (-100) 314 0 0) (f7 0 174 (-1050) 35 70 105 0) (f7 0 (-901) (-2593) (-3246) (-2561) 0 35) (f7 70 (-105) (-209) (-244) (-209) (-105) 0) (f7 35 (-140) (-2588) (-3241) (-244) (-140) 0) (f7 0 (-105) (-1262) (-244) (-209) (-105) 140) (f7 0 0 (-105) (-140) (-105) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 101 384 133 0 0) (f7 0 279 174 140 174 209 0) (f7 0 (-796) 0 (-3141) 0 105 140) (f7 174 0 (-3169) (-140) (-3137) 0 105) (f7 140 (-35) (-2483) (-174) (-140) (-35) 0) (f7 0 0 (-1158) (-1449) (-1103) 0 244) (f7 0 0 0 (-35) 0 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 (-1204) 23 (-1204) 0 0) (f7 0 (-128) 0 109 23 59 0) (f7 0 (-2) 126 (-180) 76 20 (-108)) (f7 (-50) 78 204 0 (-180) 84 20) (f7 (-1279) (-50) 76 197 98 (-27) 0) (f7 0 (-13) (-52) 69 (-30) (-155) (-27)) (f7 0 0 (-1372) (-1010) (-1404) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 158 59 (-215) 0 0) (f7 0 155 30 (-69) 52 13 0) (f7 0 27 (-471) (-919) (-76) 50 178) (f7 (-20) (-84) (-919) (-1367) (-919) (-78) 50) (f7 108 (-20) (-76) (-919) (-471) 2 0) (f7 0 (-59) (-23) (-109) 0 128 (-1055)) (f7 0 0 105 (-23) (-414) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 114 (-724) (-992) 0 0) (f7 0 (-92) 52 114 75 (-444) 0) (f7 0 50 32 (-256) 144 72 167) (f7 2 146 0 144 0 167 (-766)) (f7 (-1067) 2 144 0 144 25 0) (f7 0 (-142) 0 107 23 (-494) (-2312)) (f7 0 0 107 (-830) 107 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 (-107) 37 (-107) 0 0) (f7 0 119 (-23) (-153) 0 142 0) (f7 0 (-25) (-619) 0 (-619) (-2) 142) (f7 (-23) (-167) (-1099) 144 (-1099) (-146) (-2)) (f7 (-167) (-72) (-144) 0 (-32) (-50) 0) (f7 0 69 (-75) (-114) (-52) 92 236) (f7 0 0 69 30 (-306) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 (-230) (-406) (-964) 0 0) (f7 0 (-419) (-240) (-230) (-217) (-393) 0) (f7 0 (-243) (-64) (-804) (-452) (-217) (-1026)) (f7 (-400) (-224) 112 288 (-804) (-294) (-802)) (f7 (-466) (-290) (-452) 112 (-452) (-267) 0) (f7 0 (-617) (-290) (-282) (-267) (-443) (-2092)) (f7 0 0 (-430) (-866) (-1164) 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 443 458 430 0 0) (f7 0 443 240 0 217 466 0) (f7 0 267 (-594) (-112) 64 240 466) (f7 470 294 (-1138) 64 (-112) (-52) 400) (f7 393 217 64 (-112) 64 167 0) (f7 0 393 142 (-40) 240 416 595) (f7 0 0 393 406 230 0 0)
private def a0 : Fin 7 → ℤ := f7 0 0 0 (-66) 0 0 0
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 (-762) (-762) (-778) (-762) (-779) (-762) (-762)
private def a3 : Fin 7 → ℤ := f7 0 0 (-1725) 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 762 762 762 762 762 762 762
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 0 (-292) 0 0 0 0 0
private def b1 : Fin 7 → ℤ := f7 (-977) 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 57 57 57 57 0 57 57
private def b3 : Fin 7 → ℤ := f7 1465 1465 1465 1465 1465 1465 1465
private def b4 : Fin 7 → ℤ := f7 (-1522) (-1522) (-1522) (-1522) (-1522) (-1522) (-1522)
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 (-31) 34 (-50) (-98) (-80) 0 (-99)
private def a8 : Fin 7 → ℤ := f7 63 170 70 22 40 120 37
private def a9 : Fin 7 → ℤ := f7 (-936) 62 54 49 44 22 0
private def a10 : Fin 7 → ℤ := f7 14 0 (-98) (-112) (-126) (-148) (-170)
private def a11 : Fin 7 → ℤ := f7 (-249) (-254) (-268) (-137) (-121) (-84) (-89)
private def a12 : Fin 7 → ℤ := f7 9 0 (-8) (-9) (-25) (-40) (-48)
private def a13 : Fin 7 → ℤ := f7 48 10 (-6) 10 (-6) 0 (-8)
private def b7 : Fin 7 → ℤ := f7 91 40 0 26 5 31 57
private def b8 : Fin 7 → ℤ := f7 50 (-17) (-57) (-31) (-5) (-26) 0
private def b9 : Fin 7 → ℤ := f7 0 0 0 0 0 (-14) (-14)
private def b10 : Fin 7 → ℤ := f7 14 14 (-114) (-54) 14 0 0
private def b11 : Fin 7 → ℤ := f7 (-28) (-28) (-28) (-28) (-28) (-42) (-42)
private def b12 : Fin 7 → ℤ := f7 14 0 0 0 0 0 0
private def b13 : Fin 7 → ℤ := f7 14 14 0 14 0 0 0
private def a14 : Fin 7 → ℤ := f7 178 (-131) (-48) (-136) (-53) 29 112
private def a15 : Fin 7 → ℤ := f7 149 (-160) (-77) (-165) (-82) 0 82
private def a16 : Fin 7 → ℤ := f7 264 201 138 212 149 207 197
private def a17 : Fin 7 → ℤ := f7 (-140) (-171) (-187) (-219) (-235) (-224) (-324)
private def a18 : Fin 7 → ℤ := f7 13 (-3) 8 (-23) (-39) (-70) (-86)
private def b14 : Fin 7 → ℤ := f7 1907 1555 1789 1674 1758 1578 1915
private def b15 : Fin 7 → ℤ := f7 (-98) (-511) (-277) (-392) (-309) (-488) (-151)
private def b16 : Fin 7 → ℤ := f7 (-180) (-208) (-220) (-239) (-206) (-185) (-156)
private def b17 : Fin 7 → ℤ := f7 198 203 207 208 212 225 223
private def b18 : Fin 7 → ℤ := f7 (-82) (-617) (-18) (-233) 0 (-484) 5
private def a19 : Fin 7 → ℤ := f7 (-651) 0 0 0 0 0 0
private def a20 : Fin 7 → ℤ := f7 0 (-191) 0 0 0 0 0
private def a21 : Fin 7 → ℤ := f7 0 (-16) 0 (-161) (-161) 0 0
private def a22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a23 : Fin 7 → ℤ := f7 (-508) 0 0 0 0 0 0
private def b19 : Fin 7 → ℤ := f7 (-1627) (-1601) (-1605) (-1579) (-1582) (-1579) (-2226)
private def b20 : Fin 7 → ℤ := f7 (-42) (-119) (-19) (-87) (-19) 0 3
private def b21 : Fin 7 → ℤ := f7 2781 2800 2803 2800 2826 2822 2848
private def b22 : Fin 7 → ℤ := f7 (-2833) (-2836) (-2833) (-2807) (-2810) (-2784) (-2787)
private def b23 : Fin 7 → ℤ := f7 (-149) (-19) (-23) 3 0 3 (-23)
private def a24 : Fin 7 → ℤ := f7 195 147 148 100 101 (-102) (-351)
private def a25 : Fin 7 → ℤ := f7 48 0 1 (-47) (-46) (-94) (-93)
private def a26 : Fin 7 → ℤ := f7 94 95 47 48 0 1 (-663)
private def a27 : Fin 7 → ℤ := f7 93 45 46 (-2) (-1) (-49) (-48)
private def a28 : Fin 7 → ℤ := f7 (-49) 95 47 48 0 1 (-663)
private def b24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b25 : Fin 7 → ℤ := f7 (-409) 0 0 0 0 0 0
private def b26 : Fin 7 → ℤ := f7 (-548) 0 0 0 0 0 0
private def b27 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b28 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a29 : Fin 7 → ℤ := f7 60 50 40 30 20 10 0
private def a30 : Fin 7 → ℤ := f7 20 10 0 (-10) (-40) (-30) (-40)
private def a31 : Fin 7 → ℤ := f7 4 (-6) (-16) (-26) (-36) (-46) (-56)
private def a32 : Fin 7 → ℤ := f7 146 136 126 116 106 96 0
private def a33 : Fin 7 → ℤ := f7 (-40) (-50) (-60) (-70) (-80) (-90) (-100)
private def b29 : Fin 7 → ℤ := f7 32 0 0 (-54) (-32) (-64) (-64)
private def b30 : Fin 7 → ℤ := f7 731 1546 1541 1541 1509 1510 1478
private def b31 : Fin 7 → ℤ := f7 293 261 261 229 230 198 198
private def b32 : Fin 7 → ℤ := f7 (-1834) (-1834) (-1866) (-1866) (-1898) (-1898) (-1930)
private def b33 : Fin 7 → ℤ := f7 159 127 127 95 73 63 64
private def a34 : Fin 7 → ℤ := f7 (-1743) (-1720) (-1763) (-1786) (-1763) (-1770) (-1793)
private def a35 : Fin 7 → ℤ := f7 (-23) 0 (-43) (-65) (-72) (-50) (-72)
private def a36 : Fin 7 → ℤ := f7 20 43 0 (-23) (-30) (-7) (-30)
private def b34 : Fin 7 → ℤ := f7 34 40 10 0 (-49) 8 14
private def b35 : Fin 7 → ℤ := f7 (-767) (-775) (-805) (-815) (-809) (-752) (-801)
private def b36 : Fin 7 → ℤ := f7 (-257) (-319) (-316) (-346) (-345) (-283) (-293)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a17 (xIdx s) + b17 (yIdx s)
  | 4 => a30 (xIdx s) + b30 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a19 (xIdx s) + a26 (xIdx s) + b19 (yIdx s) + b26 (yIdx s)
  | 7 => a16 (xIdx s) + b16 (yIdx s)
  | 8 => m1 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 9 => m3 s + a31 (xIdx s) + b31 (yIdx s)
  | 10 => m4 s
  | 12 => a34 (xIdx s) + b34 (yIdx s)
  | 13 => m6 s + a20 (xIdx s) + a24 (xIdx s) + b20 (yIdx s) + b24 (yIdx s)
  | 14 => m8 s + a3 (xIdx s) + a11 (xIdx s) + a29 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b29 (yIdx s)
  | 15 => m9 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m11 s
  | 18 => m13 s
  | 22 => m15 s
  | 24 => a32 (xIdx s) + b32 (yIdx s)
  | 25 => a35 (xIdx s) + b35 (yIdx s)
  | 26 => m2 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 27 => m7 s + a18 (xIdx s) + a21 (xIdx s) + a25 (xIdx s) + b18 (yIdx s) + b21 (yIdx s) + b25 (yIdx s)
  | 31 => m10 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => m5 s + a5 (xIdx s) + a12 (xIdx s) + b5 (yIdx s) + b12 (yIdx s)
  | 33 => m12 s
  | 34 => a22 (xIdx s) + a27 (xIdx s) + a33 (xIdx s) + b22 (yIdx s) + b27 (yIdx s) + b33 (yIdx s)
  | 37 => m14 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a36 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b36 (yIdx s)
  | 45 => m16 s
  | 48 => a23 (xIdx s) + a28 (xIdx s) + b23 (yIdx s) + b28 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 34 && s.val != 48 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 14 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 27 && s.val == 2)) && (!(i.val == 27 && s.val == 41))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 2 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 4 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 1 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 8 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 20 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 12 * ((6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 732 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m8 s0 - 16 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 8 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 14 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 36 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 44 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-4), fun _ => 0), (26, a8, 0, fun s => 10 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 4 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 1 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 7 * s ^ 2), (7, a16, 0, fun s => 8 * s ^ 2), (3, a17, 2, fun _ => 0), (27, a18, 0, fun s => 4 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 11 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a19, 0, fun _ => 0), (13, a20, 0, fun _ => 0), (27, a21, 0, fun _ => 0), (34, a22, 0, fun _ => 0), (48, a23, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a24, 6, fun _ => 0), (27, a25, 0, fun _ => 0), (6, a26, (-6), fun _ => 0), (34, a27, 0, fun _ => 0), (48, a28, 0, fun s => 12 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 196 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a29, (-8), fun _ => 0), (4, a30, 0, fun _ => 0), (9, a31, 0, fun _ => 0), (24, a32, 0, fun _ => 0), (34, a33, 0, fun s => 8 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a34, 0, fun _ => 0), (25, a35, 0, fun _ => 0), (38, a36, 0, fun s => 24 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ -1792 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun _ => 0), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-4), fun _ => 0), (26, b8, 0, fun s => 10 * s ^ 2), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 3 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 2 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 7 * s ^ 2), (7, b16, 2, fun s => 8 * s ^ 2), (3, b17, (-2), fun _ => 0), (27, b18, 0, fun s => 4 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 1588 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b19, (-2), fun _ => 0), (13, b20, 0, fun _ => 0), (27, b21, 0, fun _ => 0), (34, b22, 0, fun _ => 0), (48, b23, 0, fun s => 6 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -1577 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b24, (-6), fun _ => 0), (27, b25, 0, fun _ => 0), (6, b26, 4, fun _ => 0), (34, b27, 0, fun _ => 0), (48, b28, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b29, 0, fun _ => 0), (4, b30, 0, fun _ => 0), (9, b31, 0, fun _ => 0), (24, b32, 0, fun _ => 0), (34, b33, 0, fun s => 8 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 2 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b34, 0, fun _ => 0), (25, b35, 0, fun _ => 0), (38, b36, 0, fun s => 24 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ -1058 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 236477 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 223022 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 34) (hq23 : q 23 = 48) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 14) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_27_2 : q 27 ≠ 2) (hne_27_41 : q 27 ≠ 41) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 27 && (q i).val == 2)) = true := by
      by_cases hi : i = 27
      · subst hi; have : ((q 27).val == 2) = false := beq_false_of_ne (fun e => hne_27_2 (Fin.ext e)); simp [this]
      · have : (i.val == 27) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 27 && (q i).val == 41)) = true := by
      by_cases hi : i = 27
      · subst hi; have : ((q 27).val == 41) = false := beq_false_of_ne (fun e => hne_27_41 (Fin.ext e)); simp [this]
      · have : (i.val == 27) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, Bool.and_true]
  have hlink : ∀ i : Fin 49, 2 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
    by_cases hk20 : i = 20
    · subst hk20; rw [hq20]; decide +kernel
    by_cases hk21 : i = 21
    · subst hk21; rw [hq21]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk43 : i = 43
    · subst hk43; rw [hq43]; decide +kernel
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 2 * (∑ i : Fin 49, W i * R (q i)) ≤ 459499 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 2 * W i * R (q i)) = 2 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 4 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 1 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : (m4 (q 10) + m5 (q 32)) - 20 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 0 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (0 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_34, Xf_14, Yf_34, Yf_14]; try ring
    rw [heq]; linarith
  have h2d_14 : (m6 (q 13) + m7 (q 27)) - 12 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 732 := by
    have hne : q 13 ≠ q 27 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_14_ok (q 13) (q 27) hne (hokS 13 (by decide)) (hokS 27 (by decide))
    have heq : (Sx q 14 ^ 2 + Sy q 14 ^ 2) = (6 + X (q 13) + X (q 27)) ^ 2 + (-6 + Y (q 13) + Y (q 27)) ^ 2 := by
      rw [Sx_14, Sy_14, hq41, Xf_42, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_15 : m8 (q 14) - 16 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m9 (q 15) + m10 (q 31)) - 8 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 14 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m11 (q 16) + m12 (q 33)) - 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m13 (q 18) + m14 (q 37)) - 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m15 (q 22) + m16 (q 45)) - 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (10 * Sx q 9 ^ 2 + 4 * Sx q 3 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx1 1 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27)) - (7 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 4 * Sx q 4 ^ 2) ≤ 11 := by
    convert chainVal_zero_le_dpList xq sx2 11 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_6, Xf_1, Xf_14, Xf_0]; ring
  have hcx_3 : (a19 (xq 6) + a20 (xq 13) + a21 (xq 27) + a22 (xq 34) + a23 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a24 (xq 13) + a25 (xq 27) + a26 (xq 6) + a27 (xq 34) + a28 (xq 48)) - (12 * Sx q 7 ^ 2) ≤ 196 := by
    convert chainVal_zero_le_dpList xq sx4 196 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq41, Xf_5, Xf_42]; ring
  have hcx_5 : (a29 (xq 14) + a30 (xq 4) + a31 (xq 9) + a32 (xq 24) + a33 (xq 34)) - (8 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a34 (xq 12) + a35 (xq 25) + a36 (xq 38)) - (24 * Sx q 13 ^ 2) ≤ -1792 := by
    convert chainVal_zero_le_dpList xq sx6 (-1792) dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (10 * Sy q 9 ^ 2 + 3 * Sy q 3 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy1 2 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27)) - (7 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 4 * Sy q 4 ^ 2) ≤ 1588 := by
    convert chainVal_zero_le_dpList yq sy2 1588 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_6, Yf_1, Yf_14, Yf_0]; ring
  have hcy_3 : (b19 (yq 6) + b20 (yq 13) + b21 (yq 27) + b22 (yq 34) + b23 (yq 48)) - (6 * Sy q 7 ^ 2) ≤ -1577 := by
    convert chainVal_zero_le_dpList yq sy3 (-1577) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq41, Yf_5, Yf_42]; ring
  have hcy_4 : (b24 (yq 13) + b25 (yq 27) + b26 (yq 6) + b27 (yq 34) + b28 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b29 (yq 14) + b30 (yq 4) + b31 (yq 9) + b32 (yq 24) + b33 (yq 34)) - (8 * Sy q 5 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy5 2 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b34 (yq 12) + b35 (yq 25) + b36 (yq 38)) - (24 * Sy q 13 ^ 2) ≤ -1058 := by
    convert chainVal_zero_le_dpList yq sy6 (-1058) dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_21 : 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) = 48 := by
    rw [Sx_21, Sy_21, hq20, hq41, Xf_5, Xf_42, Yf_5, Yf_42]; decide +kernel
  have hz_22 : 10 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) = 0 := by
    rw [Sx_22, Sy_22, hq21, hq43, Xf_34, Xf_14, Yf_34, Yf_14]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9)) + (m4 (q 10) + m5 (q 32)) + (m6 (q 13) + m7 (q 27)) + (m8 (q 14)) + (m9 (q 15) + m10 (q 31)) + (m11 (q 16) + m12 (q 33)) + (m13 (q 18) + m14 (q 37)) + (m15 (q 22) + m16 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3) + a18 (xq 27)) + (a19 (xq 6) + a20 (xq 13) + a21 (xq 27) + a22 (xq 34) + a23 (xq 48)) + (a24 (xq 13) + a25 (xq 27) + a26 (xq 6) + a27 (xq 34) + a28 (xq 48)) + (a29 (xq 14) + a30 (xq 4) + a31 (xq 9) + a32 (xq 24) + a33 (xq 34)) + (a34 (xq 12) + a35 (xq 25) + a36 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3) + b18 (yq 27)) + (b19 (yq 6) + b20 (yq 13) + b21 (yq 27) + b22 (yq 34) + b23 (yq 48)) + (b24 (yq 13) + b25 (yq 27) + b26 (yq 6) + b27 (yq 34) + b28 (yq 48)) + (b29 (yq 14) + b30 (yq 4) + b31 (yq 9) + b32 (yq 24) + b33 (yq 34)) + (b34 (yq 12) + b35 (yq 25) + b36 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a30 (xq 4) + b30 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a19 (xq 6) + a26 (xq 6) + b19 (yq 6) + b26 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m1 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m3 (q 9) + a31 (xq 9) + b31 (yq 9)) + (m4 (q 10)) + 0 + (a34 (xq 12) + b34 (yq 12)) + (m6 (q 13) + a20 (xq 13) + a24 (xq 13) + b20 (yq 13) + b24 (yq 13)) + (m8 (q 14) + a3 (xq 14) + a11 (xq 14) + a29 (xq 14) + b3 (yq 14) + b11 (yq 14) + b29 (yq 14)) + (m9 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m11 (q 16)) + 0 + (m13 (q 18)) + 0 + 0 + 0 + (m15 (q 22)) + 0 + (a32 (xq 24) + b32 (yq 24)) + (a35 (xq 25) + b35 (yq 25)) + (m2 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + (m7 (q 27) + a18 (xq 27) + a21 (xq 27) + a25 (xq 27) + b18 (yq 27) + b21 (yq 27) + b25 (yq 27)) + 0 + 0 + 0 + (m10 (q 31) + a15 (xq 31) + b15 (yq 31)) + (m5 (q 32) + a5 (xq 32) + a12 (xq 32) + b5 (yq 32) + b12 (yq 32)) + (m12 (q 33)) + (a22 (xq 34) + a27 (xq 34) + a33 (xq 34) + b22 (yq 34) + b27 (yq 34) + b33 (yq 34)) + 0 + 0 + (m14 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a36 (xq 38) + b6 (yq 38) + b13 (yq 38) + b36 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m16 (q 45)) + 0 + 0 + (a23 (xq 48) + a28 (xq 48) + b23 (yq 48) + b28 (yq 48)) = _; abel
  have hbud : (4 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 1 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 20 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 12 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 16 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 8 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 10 * Sx q 9 ^ 2 + 4 * Sx q 3 ^ 2 + 7 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 4 * Sx q 4 ^ 2 + 12 * Sx q 7 ^ 2 + 8 * Sx q 5 ^ 2 + 24 * Sx q 13 ^ 2 + 10 * Sy q 9 ^ 2 + 3 * Sy q 3 ^ 2 + 7 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 4 * Sy q 4 ^ 2 + 6 * Sy q 7 ^ 2 + 8 * Sy q 5 ^ 2 + 24 * Sy q 13 ^ 2) + 176 ≤ 2 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 3), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_11, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L3

namespace L4
private def U : Fin 49 → ℤ := f49 (f7 (-6560) (-3488) (-2464) 12381 (-1791) 0 1) (f7 1604 1 1 56 133952 1 0) (f7 0 26500 (-2794) 135616 (-1514) 137280 122304) (f7 85120 (-640) 231552 1390 6110 1 130624) (f7 (-6560) 163904 (-6560) 26152 0 4259 0) (f7 233856 (-6560) 5539 11985 157248 (-6560) 236160) (f7 (-6560) 100480 142272 10742 (-6560) 259200 1)
private def V : Fin 49 → ℤ := f49 (f7 0 0 64200 56456 64205 0 0) (f7 0 49163 29064 22941 28715 48813 0) (f7 0 29064 12832 9696 12832 28715 64808) (f7 57176 23325 9696 6560 9696 23293 56827) (f7 65048 29341 12832 9696 12832 28992 0) (f7 0 49440 29341 23296 28992 49091 0) (f7 0 0 65613 57357 65928 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 1152 512 128 0 0) (f7 0 2176 1280 640 256 128 0) (f7 0 2560 1664 1024 640 512 640) (f7 4352 3200 2304 1664 1280 1152 1280) (f7 5248 4096 3200 2560 2176 2048 0) (f7 0 5248 4352 3712 3328 3200 0) (f7 0 0 5760 5120 4736 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 (-8424) 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 (-8147) 0 0 0) (f7 0 0 0 (-1648) 0 0 0) (f7 0 0 0 0 0 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 (-1571) 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 27752 29032 30824 0 0) (f7 0 24680 25448 26728 28520 30824 0) (f7 0 22888 23656 24936 26728 29032 31848) (f7 21352 21608 22376 23656 25448 27752 30568) (f7 20584 20840 21608 22888 24680 26984 0) (f7 0 20584 21352 22632 24424 26728 0) (f7 0 0 21608 22888 24680 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 (-1280) (-5248) (-931) 0 0) (f7 0 (-3651) (-640) (-213) (-291) (-931) 0) (f7 0 (-640) 0 640 (-1496) (-291) (-7904)) (f7 (-1237) (-597) (-4056) 0 (-4056) (-565) (-5619)) (f7 (-1280) (-640) 0 (-4056) 0 (-568) 0) (f7 0 (-3928) (-640) (-568) (-568) (-3579) 0) (f7 0 0 (-1280) (-1208) (-9024) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 1208 1208 1280 0 0) (f7 0 1208 568 568 640 1280 0) (f7 0 568 0 640 0 640 1280) (f7 776 565 640 0 640 597 1237) (f7 729 291 (-9007) (-640) 0 640 0) (f7 0 931 291 0 640 1280 0) (f7 0 0 931 853 1280 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 18688 18688 18688 0 0) (f7 0 18688 18688 18688 18688 18688 0) (f7 0 18688 18688 18688 18688 18688 18688) (f7 18688 18688 18688 18688 18688 18688 18688) (f7 18688 18688 18688 18688 18688 18688 0) (f7 0 18688 18688 18688 18688 18688 0) (f7 0 0 18688 18688 18688 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 25600 25088 25600 0 0) (f7 0 20480 18944 18432 18944 20480 0) (f7 0 14848 13312 12800 13312 14848 17408) (f7 12800 10240 8704 8192 8704 10240 12800) (f7 9216 6656 5120 4608 5120 6656 0) (f7 0 4096 2560 2048 2560 4096 0) (f7 0 0 1024 512 1024 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 8162 228 1914 0 0) (f7 0 (-1665) (-9693) (-12690) (-9029) (-1255) 0) (f7 0 5761 (-21589) (-27573) 480 0 480) (f7 355 4321 (-26915) 480 0 (-12325) 0) (f7 6666 (-8615) (-20232) 0 (-480) (-8205) 0) (f7 0 495 (-7533) 480 (-6869) 905 0) (f7 0 0 905 425 905 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 1605 5761 1914 0 0) (f7 0 1031 (-6997) 3361 (-6333) 1440 0) (f7 0 (-9695) 3361 1920 (-21275) 0 480) (f7 7682 4321 (-26915) 480 (-26600) (-12325) 0) (f7 6666 3841 (-20232) 0 (-480) 0 0) (f7 0 2825 1385 480 0 905 0) (f7 0 0 905 425 905 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 (-9565) (-7005) 1024 0 0) (f7 0 (-411) (-349) 675 0 (-61) 0) (f7 0 (-349) 331 (-1717) 331 0 (-1024)) (f7 (-627) 397 1421 4416 0 237 0) (f7 (-10413) (-627) 397 1344 747 (-277) 0) (f7 0 (-1651) (-627) 320 (-277) (-4824) 0) (f7 0 0 397 (-627) (-1301) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 1301 627 (-397) 0 0) (f7 0 1301 277 (-320) 627 1651 0) (f7 0 277 (-3651) (-3392) (-2368) 627 1651) (f7 (-955) (-320) (-3392) (-10819) (-7235) (-397) 627) (f7 1024 0 (-3651) (-7235) (-2368) 349 0) (f7 0 61 0 (-675) 349 411 0) (f7 0 0 (-1024) 0 1373 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 (-8285) 0 (-8291) 0 0) (f7 0 (-1179) (-349) 333 0 (-1152) 0) (f7 0 (-349) 525 0 1152 0 (-8893)) (f7 (-6701) 525 (-2741) (-5045) (-2741) (-19) (-6352)) (f7 (-9133) (-627) 525 (-2741) 875 (-277) 0) (f7 0 (-4405) (-627) (-21) (-277) (-4056) 0) (f7 0 0 (-21) (-1173) (-21) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 21 1173 21 0 0) (f7 0 1429 277 21 627 1779 0) (f7 0 277 (-4419) 277 (-4419) 627 (-587)) (f7 1171 19 (-8259) 1152 627 (-928) 419) (f7 1152 0 (-1152) (-8259) (-525) 349 0) (f7 0 1152 0 (-333) 349 1179 0) (f7 0 0 1152 0 0 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 (-4040) 707 277 0 0) (f7 0 (-72) 1336 1507 1685 (-557) 0) (f7 0 1336 1507 (-3104) 1507 1685 (-4648)) (f7 (-2968) 1123 (-3104) (-5920) (-3104) 1507 525) (f7 669 1059 (-288) (-3104) 0 1408 0) (f7 0 (-1184) 1059 1213 1408 0 0) (f7 0 0 (-5453) (-195) 0 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 195 349 0 0) (f7 0 0 (-1408) (-3731) (-2016) 349 0) (f7 0 (-2365) 0 (-12949) (-8597) (-1059) (-669)) (f7 (-525) (-4115) (-99) 1309 (-99) (-4083) 285) (f7 (-277) (-1685) (-8597) (-99) (-8597) (-1336) 0) (f7 0 (-277) (-2643) (-1507) (-1336) 72 0) (f7 0 0 (-277) (-707) 72 0 0)
private def a0 : Fin 7 → ℤ := f7 56683 56683 56683 55453 56683 56683 56683
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 (-733) 0 (-1017) 0 0
private def a3 : Fin 7 → ℤ := f7 (-19064) (-19064) (-19064) (-19064) (-19064) (-19064) (-19064)
private def a4 : Fin 7 → ℤ := f7 7741 7741 7008 7741 6724 7741 7741
private def a5 : Fin 7 → ℤ := f7 11323 11323 11323 11323 11323 11323 11323
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 0 0 (-1019) 0 0 0 0
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 (-829) 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 1104 669 189 0 196 392 203
private def a8 : Fin 7 → ℤ := f7 712 277 (-203) (-392) (-196) 0 (-189)
private def a9 : Fin 7 → ℤ := f7 355 259 163 81 0 (-96) (-192)
private def a10 : Fin 7 → ℤ := f7 (-43576) (-43672) (-44691) (-43864) (-43945) (-44041) (-44123)
private def a11 : Fin 7 → ℤ := f7 43849 43768 43672 43576 43480 43399 43317
private def a12 : Fin 7 → ℤ := f7 709 613 517 421 340 259 163
private def a13 : Fin 7 → ℤ := f7 0 (-259) (-1368) (-259) (-355) (-451) (-547)
private def b7 : Fin 7 → ℤ := f7 7240 7000 6616 6376 6136 7349 7109
private def b8 : Fin 7 → ℤ := f7 (-109) (-349) (-733) (-973) (-1213) 0 (-240)
private def b9 : Fin 7 → ℤ := f7 (-8137) 0 0 0 0 0 0
private def b10 : Fin 7 → ℤ := f7 0 (-2397) 0 (-379) 0 0 0
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-5651)
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a14 : Fin 7 → ℤ := f7 497 530 819 0 (-539) (-1907) (-217)
private def a15 : Fin 7 → ℤ := f7 497 (-2165) 819 0 (-539) (-1907) (-217)
private def a16 : Fin 7 → ℤ := f7 139 (-177) (-708) (-1024) (-1152) (-768) (-763)
private def a17 : Fin 7 → ℤ := f7 1152 1280 1408 1644 1131 1003 (-2309)
private def b14 : Fin 7 → ℤ := f7 (-509) (-287) 0 (-160) (-315) (-347) 195
private def b15 : Fin 7 → ℤ := f7 (-163) 60 347 187 32 0 541
private def b16 : Fin 7 → ℤ := f7 11940 11754 11626 11498 11880 12262 12290
private def b17 : Fin 7 → ℤ := f7 (-12196) (-11812) (-11684) (-11556) (-11335) (-10951) (-14980)
private def a18 : Fin 7 → ℤ := f7 581 581 581 581 488 581 581
private def a19 : Fin 7 → ℤ := f7 0 0 0 0 (-15491) 0 0
private def a20 : Fin 7 → ℤ := f7 6515 6027 6515 6515 6515 6515 6515
private def a21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-4843)
private def b18 : Fin 7 → ℤ := f7 (-563) (-341) (-349) (-128) 0 128 213
private def b19 : Fin 7 → ℤ := f7 (-136) (-8) 213 205 427 555 683
private def b20 : Fin 7 → ℤ := f7 (-683) (-555) (-469) (-341) (-213) 8 0
private def b21 : Fin 7 → ℤ := f7 (-435) (-213) (-221) 0 128 256 (-4595)
private def a22 : Fin 7 → ℤ := f7 1635 3456 (-1981) (-2576) 13555 18461 24123
private def a23 : Fin 7 → ℤ := f7 0 (-99) (-184) (-269) (-368) (-453) (-552)
private def a24 : Fin 7 → ℤ := f7 355 269 171 85 (-13) (-99) (-184)
private def a25 : Fin 7 → ℤ := f7 59 355 269 184 85 0 (-99)
private def b22 : Fin 7 → ℤ := f7 3456 (-3203) 384 (-376) 165 (-3416) 3456
private def b23 : Fin 7 → ℤ := f7 0 0 0 0 0 (-120) 0
private def b24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b25 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a26 : Fin 7 → ℤ := f7 (-336) (-549) (-611) (-672) (-928) (-947) (-965)
private def a27 : Fin 7 → ℤ := f7 611 355 336 317 61 0 (-61)
private def a28 : Fin 7 → ℤ := f7 (-7435) (-7691) (-7709) (-7728) (-7984) (-8045) (-8107)
private def a29 : Fin 7 → ℤ := f7 7472 7216 7197 7179 6923 6861 0
private def a30 : Fin 7 → ℤ := f7 1832 1576 1515 1453 1197 1179 1160
private def b26 : Fin 7 → ℤ := f7 629 (-4732) 315 59 0 (-256) (-512)
private def b27 : Fin 7 → ℤ := f7 (-6741) 571 315 256 0 (-59) (-315)
private def b28 : Fin 7 → ℤ := f7 1200 944 885 (-139) 373 (-3773) 59
private def b29 : Fin 7 → ℤ := f7 (-9413) (-9472) (-9728) (-9787) (-10043) (-10101) (-10357)
private def b30 : Fin 7 → ℤ := f7 9216 8960 8901 8645 8587 8331 8272
private def a31 : Fin 7 → ℤ := f7 901 893 192 184 115 616 0
private def a32 : Fin 7 → ℤ := f7 901 893 192 184 115 616 0
private def a33 : Fin 7 → ℤ := f7 (-731) (-992) (-893) (-1509) (-1517) (-1077) (-1085)
private def b31 : Fin 7 → ℤ := f7 (-1757) (-1749) (-2067) (-2075) (-2067) (-1400) (-1392)
private def b32 : Fin 7 → ℤ := f7 (-685) (-357) (-691) (-683) (-675) (-8) (-336)
private def b33 : Fin 7 → ℤ := f7 0 8 (-573) (-317) (-579) 357 349
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a17 (xIdx s) + b17 (yIdx s)
  | 4 => a27 (xIdx s) + b27 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a18 (xIdx s) + a23 (xIdx s) + b18 (yIdx s) + b23 (yIdx s)
  | 7 => a16 (xIdx s) + b16 (yIdx s)
  | 8 => m1 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 9 => m3 s + a28 (xIdx s) + b28 (yIdx s)
  | 10 => m4 s
  | 12 => a31 (xIdx s) + b31 (yIdx s)
  | 13 => m6 s + a19 (xIdx s) + a22 (xIdx s) + b19 (yIdx s) + b22 (yIdx s)
  | 14 => m7 s + a3 (xIdx s) + a11 (xIdx s) + a26 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b26 (yIdx s)
  | 15 => m8 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m10 s
  | 18 => m12 s
  | 22 => m14 s
  | 24 => a29 (xIdx s) + b29 (yIdx s)
  | 25 => a32 (xIdx s) + b32 (yIdx s)
  | 26 => m2 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m9 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => m5 s + a5 (xIdx s) + a12 (xIdx s) + b5 (yIdx s) + b12 (yIdx s)
  | 33 => m11 s
  | 34 => a20 (xIdx s) + a24 (xIdx s) + a30 (xIdx s) + b20 (yIdx s) + b24 (yIdx s) + b30 (yIdx s)
  | 37 => m13 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a33 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b33 (yIdx s)
  | 45 => m15 s
  | 48 => a21 (xIdx s) + a25 (xIdx s) + b21 (yIdx s) + b25 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 35 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 34 && s.val != 48 && s.val != 41 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 14 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 9 && s.val == 28)) && (!(i.val == 9 && s.val == 36))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 32 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 0 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 64 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 20328 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 160 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 0 * ((10 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 18688 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m7 s0 - 128 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 120 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 427 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 56683 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-4), fun _ => 0), (26, a8, 0, fun s => 96 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 24 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 0 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 7 * s ^ 2), (7, a16, 0, fun s => 64 * s ^ 2), (3, a17, 6, fun s => 32 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 667 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a18, 4, fun _ => 0), (13, a19, 0, fun _ => 0), (34, a20, 0, fun _ => 0), (48, a21, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 7096 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a22, 10, fun s => 96 * s ^ 2), (6, a23, (-6), fun _ => 0), (34, a24, 0, fun _ => 0), (48, a25, 0, fun s => 24 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 3 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a26, (-8), fun _ => 0), (4, a27, 0, fun _ => 0), (9, a28, 0, fun _ => 0), (24, a29, 0, fun _ => 0), (34, a30, 0, fun s => 64 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 1 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a31, 0, fun _ => 0), (25, a32, 0, fun _ => 0), (38, a33, 0, fun s => 192 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun _ => 0), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-4), fun _ => 0), (26, b8, 0, fun s => 96 * s ^ 2), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 6376 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 7 * s ^ 2), (7, b16, 2, fun s => 64 * s ^ 2), (3, b17, 4, fun s => 32 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 230 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b18, 4, fun _ => 0), (13, b19, 0, fun _ => 0), (34, b20, 0, fun _ => 0), (48, b21, 0, fun s => 55 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -339 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b22, 0, fun s => 96 * s ^ 2), (6, b23, 4, fun _ => 0), (34, b24, 0, fun _ => 0), (48, b25, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b26, 0, fun _ => 0), (4, b27, 0, fun _ => 0), (9, b28, 0, fun _ => 0), (24, b29, 0, fun _ => 0), (34, b30, 0, fun s => 64 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 1 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b31, 0, fun _ => 0), (25, b32, 0, fun _ => 0), (38, b33, 0, fun s => 192 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ -2074 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 2317681 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1235876 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 34) (hq23 : q 23 = 48) (hq27 : q 27 = 41) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 14) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_9_28 : q 9 ≠ 28) (hne_9_36 : q 9 ≠ 36) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 9 && (q i).val == 28)) = true := by
      by_cases hi : i = 9
      · subst hi; have : ((q 9).val == 28) = false := beq_false_of_ne (fun e => hne_9_28 (Fin.ext e)); simp [this]
      · have : (i.val == 9) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 9 && (q i).val == 36)) = true := by
      by_cases hi : i = 9
      · subst hi; have : ((q 9).val == 36) = false := beq_false_of_ne (fun e => hne_9_36 (Fin.ext e)); simp [this]
      · have : (i.val == 9) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, Bool.and_true]
  have hlink : ∀ i : Fin 49, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
    by_cases hk20 : i = 20
    · subst hk20; rw [hq20]; decide +kernel
    by_cases hk21 : i = 21
    · subst hk21; rw [hq21]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk27 : i = 27
    · subst hk27; rw [hq27]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk43 : i = 43
    · subst hk43; rw [hq43]; decide +kernel
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3553557 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 32 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 0 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m3 (q 9) - 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 20328 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : (m4 (q 10) + m5 (q 32)) - 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 0 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (0 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_34, Xf_14, Yf_34, Yf_14]; try ring
    rw [heq]; linarith
  have h2d_14 : m6 (q 13) - 0 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 18688 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_41, Xf_42, Yf_41, Yf_42]; linarith
  have h2d_15 : m7 (q 14) - 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m8 (q 15) + m9 (q 31)) - 120 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 427 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m10 (q 16) + m11 (q 33)) - 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m12 (q 18) + m13 (q 37)) - 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m14 (q 22) + m15 (q 45)) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (0) ≤ 56683 := by
    convert chainVal_zero_le_dpList xq sx0 56683 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (96 * Sx q 9 ^ 2 + 24 * Sx q 3 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx1 0 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) - (7 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2) ≤ 667 := by
    convert chainVal_zero_le_dpList xq sx2 667 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_41, Xf_6, Xf_1, Xf_14, Xf_0]; ring
  have hcx_3 : (a18 (xq 6) + a19 (xq 13) + a20 (xq 34) + a21 (xq 48)) - (0) ≤ 7096 := by
    convert chainVal_zero_le_dpList xq sx3 7096 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a22 (xq 13) + a23 (xq 6) + a24 (xq 34) + a25 (xq 48)) - (96 * Sx q 14 ^ 2 + 24 * Sx q 7 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx4 3 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq20, hq27, hq41, Xf_5, Xf_41, Xf_42]; ring
  have hcx_5 : (a26 (xq 14) + a27 (xq 4) + a28 (xq 9) + a29 (xq 24) + a30 (xq 34)) - (64 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx5 1 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq19, hq29, hq39, hq44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a31 (xq 12) + a32 (xq 25) + a33 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx6 0 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (96 * Sy q 9 ^ 2) ≤ 6376 := by
    convert chainVal_zero_le_dpList yq sy1 6376 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, hq44, Yf_43, Yf_6, Yf_7]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) - (7 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2) ≤ 230 := by
    convert chainVal_zero_le_dpList yq sy2 230 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_41, Yf_6, Yf_1, Yf_14, Yf_0]; ring
  have hcy_3 : (b18 (yq 6) + b19 (yq 13) + b20 (yq 34) + b21 (yq 48)) - (55 * Sy q 7 ^ 2) ≤ -339 := by
    convert chainVal_zero_le_dpList yq sy3 (-339) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_5, Yf_41, Yf_42]; ring
  have hcy_4 : (b22 (yq 13) + b23 (yq 6) + b24 (yq 34) + b25 (yq 48)) - (96 * Sy q 14 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_14, hq27, hq41, Yf_41, Yf_42]; ring
  have hcy_5 : (b26 (yq 14) + b27 (yq 4) + b28 (yq 9) + b29 (yq 24) + b30 (yq 34)) - (64 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy5 1 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq19, hq29, hq39, hq44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b31 (yq 12) + b32 (yq 25) + b33 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ -2074 := by
    convert chainVal_zero_le_dpList yq sy6 (-2074) dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_21 : 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) = 48 := by
    rw [Sx_21, Sy_21, hq20, hq41, Xf_5, Xf_42, Yf_5, Yf_42]; decide +kernel
  have hz_22 : 10 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) = 0 := by
    rw [Sx_22, Sy_22, hq21, hq43, Xf_34, Xf_14, Yf_34, Yf_14]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 9)) + (m4 (q 10) + m5 (q 32)) + (m6 (q 13)) + (m7 (q 14)) + (m8 (q 15) + m9 (q 31)) + (m10 (q 16) + m11 (q 33)) + (m12 (q 18) + m13 (q 37)) + (m14 (q 22) + m15 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) + (a18 (xq 6) + a19 (xq 13) + a20 (xq 34) + a21 (xq 48)) + (a22 (xq 13) + a23 (xq 6) + a24 (xq 34) + a25 (xq 48)) + (a26 (xq 14) + a27 (xq 4) + a28 (xq 9) + a29 (xq 24) + a30 (xq 34)) + (a31 (xq 12) + a32 (xq 25) + a33 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) + (b18 (yq 6) + b19 (yq 13) + b20 (yq 34) + b21 (yq 48)) + (b22 (yq 13) + b23 (yq 6) + b24 (yq 34) + b25 (yq 48)) + (b26 (yq 14) + b27 (yq 4) + b28 (yq 9) + b29 (yq 24) + b30 (yq 34)) + (b31 (yq 12) + b32 (yq 25) + b33 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a27 (xq 4) + b27 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a18 (xq 6) + a23 (xq 6) + b18 (yq 6) + b23 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m1 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + (m3 (q 9) + a28 (xq 9) + b28 (yq 9)) + (m4 (q 10)) + 0 + (a31 (xq 12) + b31 (yq 12)) + (m6 (q 13) + a19 (xq 13) + a22 (xq 13) + b19 (yq 13) + b22 (yq 13)) + (m7 (q 14) + a3 (xq 14) + a11 (xq 14) + a26 (xq 14) + b3 (yq 14) + b11 (yq 14) + b26 (yq 14)) + (m8 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m10 (q 16)) + 0 + (m12 (q 18)) + 0 + 0 + 0 + (m14 (q 22)) + 0 + (a29 (xq 24) + b29 (yq 24)) + (a32 (xq 25) + b32 (yq 25)) + (m2 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m9 (q 31) + a15 (xq 31) + b15 (yq 31)) + (m5 (q 32) + a5 (xq 32) + a12 (xq 32) + b5 (yq 32) + b12 (yq 32)) + (m11 (q 33)) + (a20 (xq 34) + a24 (xq 34) + a30 (xq 34) + b20 (yq 34) + b24 (yq 34) + b30 (yq 34)) + 0 + 0 + (m13 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a33 (xq 38) + b6 (yq 38) + b13 (yq 38) + b33 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m15 (q 45)) + 0 + 0 + (a21 (xq 48) + a25 (xq 48) + b21 (yq 48) + b25 (yq 48)) = _; abel
  have hbud : (32 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 0 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 64 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 0 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 120 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 96 * Sx q 9 ^ 2 + 24 * Sx q 3 ^ 2 + 7 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2 + 96 * Sx q 14 ^ 2 + 24 * Sx q 7 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 96 * Sy q 9 ^ 2 + 7 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2 + 55 * Sy q 7 ^ 2 + 96 * Sy q 14 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 1408 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_12, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_10, h2d_11, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L4


private noncomputable def toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective (fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j h => hinj (by
      have hv : 7 * (g i).1.val + (g i).2.val = 7 * (g j).1.val + (g j).2.val := congrArg Fin.val h
      have h1 := (g i).2.isLt; have h2 := (g j).2.isLt
      ext <;> omega))

/-- Subcase g 9 = (5, 1). -/
def H1 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  g 47 = (0, 0) → g 23 = (6, 6) → g 35 = (0, 6) → g 41 = (6, 0) →
  g 11 = (5, 0) → g 17 = (6, 1) →
  g 44 = (1, 0) → g 19 = (6, 5) → g 29 = (1, 6) → g 39 = (0, 1) →
  g 20 = (0, 5) → g 43 = (2, 0) → g 21 = (4, 6) → g 27 = (5, 6) → g 9 = (5, 1) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)

/-- Subcase g 9 = (4, 0). -/
def H2 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  g 47 = (0, 0) → g 23 = (6, 6) → g 35 = (0, 6) → g 41 = (6, 0) →
  g 11 = (5, 0) → g 17 = (6, 1) →
  g 44 = (1, 0) → g 19 = (6, 5) → g 29 = (1, 6) → g 39 = (0, 1) →
  g 20 = (0, 5) → g 43 = (2, 0) → g 21 = (4, 6) → g 27 = (5, 6) → g 9 = (4, 0) →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)
  (∑ d ∈ Icc 1 (49 / 2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((x i) ^ 2 + (y i) ^ 2)) -
       (∑ i ∈ s, x i) ^ 2 - (∑ i ∈ s, y i) ^ 2)) ≤ 4 * (57192 : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27n2
  by_cases h43_14 : g 43 = (2, 0)
  · by_cases h21_34 : g 21 = (4, 6)
    · by_cases h27_41 : g 27 = (5, 6)
      · by_cases h9_36 : g 9 = (5, 1)
        · exact h1 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h43_14 h21_34 h27_41 h9_36
        · by_cases h9_28 : g 9 = (4, 0)
          · exact h2 g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h43_14 h21_34 h27_41 h9_28
          · let q := toPerm g hinj
            have hq : ∀ i, (q i).val = 7 * (g i).1.val + (g i).2.val := fun _ => rfl
            dsimp only; rw [obj_eq_grid g q hq]
            have hq47 : q 47 = 0 := Fin.ext (by simp [hq, h47])
            have hq23 : q 23 = 48 := Fin.ext (by simp [hq, h23])
            have hq35 : q 35 = 6 := Fin.ext (by simp [hq, h35])
            have hq41 : q 41 = 42 := Fin.ext (by simp [hq, h41])
            have hq11 : q 11 = 35 := Fin.ext (by simp [hq, h11])
            have hq17 : q 17 = 43 := Fin.ext (by simp [hq, h17])
            have hq44 : q 44 = 7 := Fin.ext (by simp [hq, h44])
            have hq19 : q 19 = 47 := Fin.ext (by simp [hq, h19])
            have hq29 : q 29 = 13 := Fin.ext (by simp [hq, h29])
            have hq39 : q 39 = 1 := Fin.ext (by simp [hq, h39])
            have hq20 : q 20 = 5 := Fin.ext (by simp [hq, h20])
            have hq43_14 : q 43 = 14 := Fin.ext (by simp [hq, h43_14])
            have hq21_34 : q 21 = 34 := Fin.ext (by simp [hq, h21_34])
            have hq27_41 : q 27 = 41 := Fin.ext (by simp [hq, h27_41])
            have hne_9_28 : q 9 ≠ 28 := fun e => h9_28 (by
              have hv : 7 * (g 9).1.val + (g 9).2.val = 28 := congrArg Fin.val e
              have hlt := (g 9).2.isLt; ext <;> (try simp) <;> omega)
            have hne_9_36 : q 9 ≠ 36 := fun e => h9_36 (by
              have hv : 7 * (g 9).1.val + (g 9).2.val = 36 := congrArg Fin.val e
              have hlt := (g 9).2.isLt; ext <;> (try simp) <;> omega)
            exact L4.bound q hq11 hq17 hq19 hq20 hq21_34 hq23 hq27_41 hq29 hq35 hq39 hq41 hq43_14 hq44 hq47 hne_9_28 hne_9_36
      · let q := toPerm g hinj
        have hq : ∀ i, (q i).val = 7 * (g i).1.val + (g i).2.val := fun _ => rfl
        dsimp only; rw [obj_eq_grid g q hq]
        have hq47 : q 47 = 0 := Fin.ext (by simp [hq, h47])
        have hq23 : q 23 = 48 := Fin.ext (by simp [hq, h23])
        have hq35 : q 35 = 6 := Fin.ext (by simp [hq, h35])
        have hq41 : q 41 = 42 := Fin.ext (by simp [hq, h41])
        have hq11 : q 11 = 35 := Fin.ext (by simp [hq, h11])
        have hq17 : q 17 = 43 := Fin.ext (by simp [hq, h17])
        have hq44 : q 44 = 7 := Fin.ext (by simp [hq, h44])
        have hq19 : q 19 = 47 := Fin.ext (by simp [hq, h19])
        have hq29 : q 29 = 13 := Fin.ext (by simp [hq, h29])
        have hq39 : q 39 = 1 := Fin.ext (by simp [hq, h39])
        have hq20 : q 20 = 5 := Fin.ext (by simp [hq, h20])
        have hq43_14 : q 43 = 14 := Fin.ext (by simp [hq, h43_14])
        have hq21_34 : q 21 = 34 := Fin.ext (by simp [hq, h21_34])
        have hne_27_2 : q 27 ≠ 2 := fun e => h27n2 (by
          have hv : 7 * (g 27).1.val + (g 27).2.val = 2 := congrArg Fin.val e
          have hlt := (g 27).2.isLt; ext <;> (try simp) <;> omega)
        have hne_27_41 : q 27 ≠ 41 := fun e => h27_41 (by
          have hv : 7 * (g 27).1.val + (g 27).2.val = 41 := congrArg Fin.val e
          have hlt := (g 27).2.isLt; ext <;> (try simp) <;> omega)
        exact L3.bound q hq11 hq17 hq19 hq20 hq21_34 hq23 hq29 hq35 hq39 hq41 hq43_14 hq44 hq47 hne_27_2 hne_27_41
    · let q := toPerm g hinj
      have hq : ∀ i, (q i).val = 7 * (g i).1.val + (g i).2.val := fun _ => rfl
      dsimp only; rw [obj_eq_grid g q hq]
      have hq47 : q 47 = 0 := Fin.ext (by simp [hq, h47])
      have hq23 : q 23 = 48 := Fin.ext (by simp [hq, h23])
      have hq35 : q 35 = 6 := Fin.ext (by simp [hq, h35])
      have hq41 : q 41 = 42 := Fin.ext (by simp [hq, h41])
      have hq11 : q 11 = 35 := Fin.ext (by simp [hq, h11])
      have hq17 : q 17 = 43 := Fin.ext (by simp [hq, h17])
      have hq44 : q 44 = 7 := Fin.ext (by simp [hq, h44])
      have hq19 : q 19 = 47 := Fin.ext (by simp [hq, h19])
      have hq29 : q 29 = 13 := Fin.ext (by simp [hq, h29])
      have hq39 : q 39 = 1 := Fin.ext (by simp [hq, h39])
      have hq20 : q 20 = 5 := Fin.ext (by simp [hq, h20])
      have hq43_14 : q 43 = 14 := Fin.ext (by simp [hq, h43_14])
      have hne_27_2 : q 27 ≠ 2 := fun e => h27n2 (by
        have hv : 7 * (g 27).1.val + (g 27).2.val = 2 := congrArg Fin.val e
        have hlt := (g 27).2.isLt; ext <;> (try simp) <;> omega)
      have hne_21_34 : q 21 ≠ 34 := fun e => h21_34 (by
        have hv : 7 * (g 21).1.val + (g 21).2.val = 34 := congrArg Fin.val e
        have hlt := (g 21).2.isLt; ext <;> (try simp) <;> omega)
      exact L2.bound q hq11 hq17 hq19 hq20 hq23 hq29 hq35 hq39 hq41 hq43_14 hq44 hq47 hne_21_34 hne_27_2
  · by_cases h43_41 : g 43 = (5, 6)
    · let q := toPerm g hinj
      have hq : ∀ i, (q i).val = 7 * (g i).1.val + (g i).2.val := fun _ => rfl
      dsimp only; rw [obj_eq_grid g q hq]
      have hq47 : q 47 = 0 := Fin.ext (by simp [hq, h47])
      have hq23 : q 23 = 48 := Fin.ext (by simp [hq, h23])
      have hq35 : q 35 = 6 := Fin.ext (by simp [hq, h35])
      have hq41 : q 41 = 42 := Fin.ext (by simp [hq, h41])
      have hq11 : q 11 = 35 := Fin.ext (by simp [hq, h11])
      have hq17 : q 17 = 43 := Fin.ext (by simp [hq, h17])
      have hq44 : q 44 = 7 := Fin.ext (by simp [hq, h44])
      have hq19 : q 19 = 47 := Fin.ext (by simp [hq, h19])
      have hq29 : q 29 = 13 := Fin.ext (by simp [hq, h29])
      have hq39 : q 39 = 1 := Fin.ext (by simp [hq, h39])
      have hq20 : q 20 = 5 := Fin.ext (by simp [hq, h20])
      have hq43_41 : q 43 = 41 := Fin.ext (by simp [hq, h43_41])
      have hne_27_2 : q 27 ≠ 2 := fun e => h27n2 (by
        have hv : 7 * (g 27).1.val + (g 27).2.val = 2 := congrArg Fin.val e
        have hlt := (g 27).2.isLt; ext <;> (try simp) <;> omega)
      exact L1.bound q hq11 hq17 hq19 hq20 hq23 hq29 hq35 hq39 hq41 hq43_41 hq44 hq47 hne_27_2
    · let q := toPerm g hinj
      have hq : ∀ i, (q i).val = 7 * (g i).1.val + (g i).2.val := fun _ => rfl
      dsimp only; rw [obj_eq_grid g q hq]
      have hq47 : q 47 = 0 := Fin.ext (by simp [hq, h47])
      have hq23 : q 23 = 48 := Fin.ext (by simp [hq, h23])
      have hq35 : q 35 = 6 := Fin.ext (by simp [hq, h35])
      have hq41 : q 41 = 42 := Fin.ext (by simp [hq, h41])
      have hq11 : q 11 = 35 := Fin.ext (by simp [hq, h11])
      have hq17 : q 17 = 43 := Fin.ext (by simp [hq, h17])
      have hq44 : q 44 = 7 := Fin.ext (by simp [hq, h44])
      have hq19 : q 19 = 47 := Fin.ext (by simp [hq, h19])
      have hq29 : q 29 = 13 := Fin.ext (by simp [hq, h29])
      have hq39 : q 39 = 1 := Fin.ext (by simp [hq, h39])
      have hq20 : q 20 = 5 := Fin.ext (by simp [hq, h20])
      have hne_27_2 : q 27 ≠ 2 := fun e => h27n2 (by
        have hv : 7 * (g 27).1.val + (g 27).2.val = 2 := congrArg Fin.val e
        have hlt := (g 27).2.isLt; ext <;> (try simp) <;> omega)
      have hne_43_14 : q 43 ≠ 14 := fun e => h43_14 (by
        have hv : 7 * (g 43).1.val + (g 43).2.val = 14 := congrArg Fin.val e
        have hlt := (g 43).2.isLt; ext <;> (try simp) <;> omega)
      have hne_43_41 : q 43 ≠ 41 := fun e => h43_41 (by
        have hv : 7 * (g 43).1.val + (g 43).2.val = 41 := congrArg Fin.val e
        have hlt := (g 43).2.isLt; ext <;> (try simp) <;> omega)
      exact L0.bound q hq11 hq17 hq19 hq20 hq23 hq29 hq35 hq39 hq41 hq44 hq47 hne_27_2 hne_43_14 hne_43_41

end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

section

/-! Proof of oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1: closes g 9 = (5, 1) via 3 LP certificates. -/

open scoped BigOperators
open Finset

namespace OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1

private def X (s : Fin 49) : ℤ := 2 * ((s.val / 7 : ℕ) : ℤ) - 6
private def Y (s : Fin 49) : ℤ := 2 * ((s.val % 7 : ℕ) : ℤ) - 6
private def R (s : Fin 49) : ℤ := (X s) ^ 2 + (Y s) ^ 2
private def xIdx (s : Fin 49) : Fin 7 := ⟨s.val / 7, by omega⟩
private def yIdx (s : Fin 49) : Fin 7 := ⟨s.val % 7, by omega⟩

private lemma xIdx_coord (s : Fin 49) : 2 * ((xIdx s).val : ℤ) - 6 = X s := rfl
private lemma yIdx_coord (s : Fin 49) : 2 * ((yIdx s).val : ℤ) - 6 = Y s := rfl

private def f7 (a0 a1 a2 a3 a4 a5 a6 : ℤ) (xi : Fin 7) : ℤ := match xi.val with
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | _ => a6

private def f49 (r0 r1 r2 r3 r4 r5 r6 : Fin 7 → ℤ) (s : Fin 49) : ℤ :=
  match s.val / 7 with
  | 0 => r0 (yIdx s) | 1 => r1 (yIdx s) | 2 => r2 (yIdx s) | 3 => r3 (yIdx s)
  | 4 => r4 (yIdx s) | 5 => r5 (yIdx s) | _ => r6 (yIdx s)

private def W (i : Fin 49) : ℤ := match i.val with
  | 0 => 49 | 1 => 73 | 2 => 81 | 3 => 97 | 4 => 85 | 5 => 121 | 6 => 91 | 7 => 121 | 8 => 111 | 9 => 125 | 10 => 89 | 11 => 161 | 12 => 85 | 13 => 133 | 14 => 141 | 15 => 145 | 16 => 81 | 17 => 163 | 18 => 85 | 19 => 165 | 20 => 147 | 21 => 133 | 22 => 93 | 23 => 201 | 24 => 85 | 25 => 109 | 26 => 111 | 27 => 157 | 28 => 49 | 29 => 197 | 30 => 49 | 31 => 145 | 32 => 121 | 33 => 105 | 34 => 127 | 35 => 203 | 36 => 49 | 37 => 109 | 38 => 117 | 39 => 189 | 40 => 49 | 41 => 205 | 42 => 49 | 43 => 157 | 44 => 171 | 45 => 117 | 46 => 49 | 47 => 225
  | _ => 91

private def phiFast (d : ℕ) : ℤ := match d with
  | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 4 | 6 => 2 | 7 => 6 | 8 => 4
  | 9 => 6 | 10 => 4 | 11 => 10 | 12 => 4 | 13 => 12 | 14 => 6 | 15 => 8 | 16 => 8
  | 17 => 16 | 18 => 6 | 19 => 18 | 20 => 8 | 21 => 12 | 22 => 10 | 23 => 22 | 24 => 8
  | _ => 0

private lemma phiFast_eq : ∀ d ∈ Icc 1 24, phiFast d = (d.totient : ℤ) := by decide +kernel

private def Sx (q : Equiv.Perm (Fin 49)) (d : ℕ) : ℤ :=
  ∑ i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1), X (q i)

private def Sy (q : Equiv.Perm (Fin 49)) (d : ℕ) : ℤ :=
  ∑ i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1), Y (q i)

private def obj (q : Equiv.Perm (Fin 49)) : ℤ :=
  (∑ i : Fin 49, W i * R (q i)) - ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2)

private lemma W_eq (i : Fin 49) :
    (∑ d ∈ Icc 1 24, if i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1) then
      (d.totient : ℤ) * ((univ.filter (fun j : Fin 49 => d ∣ j.val + 1)).card : ℤ) else 0) = W i := by
  revert i; decide +kernel

set_option maxRecDepth 4000 in
private lemma sum_fin49 (f : Fin 49 → ℤ) : (∑ i : Fin 49, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 := by
  have hu : (univ : Finset (Fin 49)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48} := by decide
  rw [hu]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel

private lemma sum_Icc24_phi (q : Equiv.Perm (Fin 49)) :
    (∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2)) = 1 * (Sx q 1 ^ 2 + Sy q 1 ^ 2) + 1 * (Sx q 2 ^ 2 + Sy q 2 ^ 2) + 2 * (Sx q 3 ^ 2 + Sy q 3 ^ 2) + 2 * (Sx q 4 ^ 2 + Sy q 4 ^ 2) + 4 * (Sx q 5 ^ 2 + Sy q 5 ^ 2) + 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 6 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) + 4 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 6 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 10 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) + 12 * (Sx q 13 ^ 2 + Sy q 13 ^ 2) + 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 8 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 8 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) + 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) + 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) + 10 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) := by
  have hu : Icc 1 24 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24} := by decide
  rw [hu]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel

private lemma sum_perm_eq (q : Equiv.Perm (Fin 49)) (V : Fin 49 → ℤ) :
    (∑ i : Fin 49, V (q i)) = ∑ s : Fin 49, V s :=
  Equiv.sum_comp q V

private lemma obj_eq_grid (g : Fin 49 → Fin 7 × Fin 7) (q : Equiv.Perm (Fin 49))
    (hq : ∀ i, (q i).val = 7 * (g i).1.val + (g i).2.val) :
    (∑ d ∈ Icc 1 (49 / 2),
      let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
      (d.totient : ℤ) * ((s.card : ℤ) * (∑ i ∈ s, ((2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)) ^ 2 +
        (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)) ^ 2)) -
        (∑ i ∈ s, (2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1))) ^ 2 -
        (∑ i ∈ s, (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1))) ^ 2)) = obj q := by
  have hx : ∀ i : Fin 49, (2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)) = X (q i) := by
    intro i; unfold X; have h1 := hq i; have h2 := (g i).2.isLt
    have hdiv : (q i).val / 7 = (g i).1.val := by omega
    rw [hdiv]; ring
  have hy : ∀ i : Fin 49, (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)) = Y (q i) := by
    intro i; unfold Y; have h1 := hq i; have h2 := (g i).2.isLt
    have hmod : (q i).val % 7 = (g i).2.val := by omega
    rw [hmod]; ring
  have h1 : ∀ d ∈ Icc 1 24,
      (d.totient : ℤ) * (((univ.filter (fun i : Fin 49 => d ∣ i.val + 1)).card : ℤ) *
        (∑ i ∈ univ.filter (fun i : Fin 49 => d ∣ i.val + 1),
          ((2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1)) ^ 2 + (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1)) ^ 2)) -
        (∑ i ∈ univ.filter (fun i : Fin 49 => d ∣ i.val + 1), (2 * ((g i).1.val : ℤ) - ((7 : ℤ) - 1))) ^ 2 -
        (∑ i ∈ univ.filter (fun i : Fin 49 => d ∣ i.val + 1), (2 * ((g i).2.val : ℤ) - ((7 : ℤ) - 1))) ^ 2) =
      (∑ i : Fin 49, (if i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1) then
        (d.totient : ℤ) * ((univ.filter (fun j : Fin 49 => d ∣ j.val + 1)).card : ℤ) else 0) * R (q i)) -
      phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    intro d hd
    simp only [hx, hy]
    rw [phiFast_eq d hd]
    unfold Sx Sy R
    have hsum : (∑ i : Fin 49, (if i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1) then
        (d.totient : ℤ) * ((univ.filter (fun j : Fin 49 => d ∣ j.val + 1)).card : ℤ) else 0) *
        (X (q i) ^ 2 + Y (q i) ^ 2)) =
      (d.totient : ℤ) * ((univ.filter (fun j : Fin 49 => d ∣ j.val + 1)).card : ℤ) *
        (∑ i ∈ univ.filter (fun j : Fin 49 => d ∣ j.val + 1), (X (q i) ^ 2 + Y (q i) ^ 2)) := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    rw [hsum]; ring
  change (∑ d ∈ Icc 1 24, _) = obj q
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
  unfold obj
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, W_eq i]

private def stepVal (M : Fin 7 → ℤ) (xi : Fin 7) (pen : ℤ → ℤ) (s : ℤ) : ℤ :=
  M xi - pen s

private def chainVal (x : Fin 49 → Fin 7) : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) → ℤ → ℤ
  | [], _ => 0
  | (i, M, fd, pen) :: rest, s =>
    let s' := s + fd + (2 * ((x i).val : ℤ) - 6)
    stepVal M (x i) pen s' + chainVal x rest s'

private def max7 (a0 a1 a2 a3 a4 a5 a6 : ℤ) : ℤ :=
  max a0 (max a1 (max a2 (max a3 (max a4 (max a5 a6)))))

private lemma le_max7 (x a0 a1 a2 a3 a4 a5 a6 : ℤ) (xi : Fin 7)
    (h : x ≤ match xi.val with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | _ => a6) :
    x ≤ max7 a0 a1 a2 a3 a4 a5 a6 := by
  unfold max7
  fin_cases xi <;> simp at h <;> omega

private def getL (l : List ℤ) (k : ℕ) : ℤ := l.getD k 0

private def stepCell (M : Fin 7 → ℤ) (pen : ℤ → ℤ) (nxt : List ℤ) (s' : ℤ) (off : ℤ) : ℤ :=
  let v (xi : Fin 7) := M xi - pen (s' + (2 * (xi.val : ℤ) - 6)) + getL nxt ((s' + (2 * (xi.val : ℤ) - 6) - off) / 2).toNat
  max7 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)

private def stepList (M : Fin 7 → ℤ) (fd : ℤ) (pen : ℤ → ℤ) (nxt : List ℤ) (off lo : ℤ) : ℕ → List ℤ
  | 0 => []
  | n + 1 => stepCell M pen nxt (lo + fd) off :: stepList M fd pen nxt off (lo + 2) n

private lemma getL_stepList (M : Fin 7 → ℤ) (fd : ℤ) (pen : ℤ → ℤ) (nxt : List ℤ) (off lo : ℤ) :
    ∀ n k, k < n → getL (stepList M fd pen nxt off lo n) k = stepCell M pen nxt (lo + 2 * (k : ℤ) + fd) off
  | 0, _, hk => by omega
  | n + 1, 0, _ => by simp [stepList, getL]
  | n + 1, k + 1, hk => by
    simp only [stepList, getL, List.getD_cons_succ]
    have ih := getL_stepList M fd pen nxt off (lo + 2) n k (by omega)
    unfold getL at ih; rw [ih]; congr 1; push_cast; ring

private def dpList : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) → ℤ → ℕ → List ℤ
  | [], _, cnt => List.replicate cnt 0
  | (_, M, fd, pen) :: rest, lo, cnt =>
    let off' := lo + fd - 6
    let nxt := dpList rest off' (cnt + 6)
    stepList M fd pen nxt off' lo cnt

private lemma dpList_bound (x : Fin 49 → Fin 7) :
    ∀ (steps : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ))) (lo : ℤ) (cnt : ℕ) (k : ℕ),
      k < cnt → chainVal x steps (lo + 2 * (k : ℤ)) ≤ getL (dpList steps lo cnt) k
  | [], lo, cnt, k, hk => by
    simp [chainVal, dpList, getL, List.getD_eq_getElem?_getD, hk]
  | (i, M, fd, pen) :: rest, lo, cnt, k, hk => by
    unfold dpList chainVal stepVal
    rw [getL_stepList M fd pen _ (lo + fd - 6) lo cnt k hk]
    set s' := lo + 2 * (k : ℤ) + fd + (2 * ((x i).val : ℤ) - 6)
    have hk' : k + (x i).val < cnt + 6 := by have := (x i).isLt; omega
    have hs' : lo + fd - 6 + 2 * ((k + (x i).val : ℕ) : ℤ) = s' := by push_cast; ring
    have ih := dpList_bound x rest (lo + fd - 6) (cnt + 6) (k + (x i).val) hk'
    rw [hs'] at ih
    have hidx : ((lo + 2 * (k : ℤ) + fd + (2 * ((x i).val : ℤ) - 6) - (lo + fd - 6)) / 2).toNat = k + (x i).val := by omega
    unfold stepCell
    refine le_max7 _ _ _ _ _ _ _ _ (x i) ?_
    have hstep : M (x i) - pen s' + chainVal x rest s' ≤
        M (x i) - pen s' + getL (dpList rest (lo + fd - 6) (cnt + 6)) (k + (x i).val) := by linarith
    have hxi : ∀ (c : Fin 7), x i = c →
        M (x i) - pen s' + chainVal x rest s' ≤
        M c - pen (lo + 2 * (k : ℤ) + fd + (2 * (c.val : ℤ) - 6)) +
          getL (dpList rest (lo + fd - 6) (cnt + 6))
            ((lo + 2 * (k : ℤ) + fd + (2 * (c.val : ℤ) - 6) - (lo + fd - 6)) / 2).toNat := by
      intro c hc; rw [← hc, hidx]; exact hstep
    have hcases : x i = 0 ∨ x i = 1 ∨ x i = 2 ∨ x i = 3 ∨ x i = 4 ∨ x i = 5 ∨ x i = 6 := by
      generalize x i = v; fin_cases v <;> simp
    rcases hcases with h | h | h | h | h | h | h <;> (have hr := hxi _ h; rw [h] at hr ⊢; exact hr)

private lemma chainVal_zero_le_dpList (x : Fin 49 → Fin 7)
    (steps : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ))) (B : ℤ)
    (hok : getL (dpList steps 0 1) 0 ≤ B) :
    chainVal x steps 0 ≤ B := by
  have h := dpList_bound x steps 0 1 0 (by omega)
  simp only [Nat.cast_zero, mul_zero, add_zero] at h
  exact le_trans h hok

private lemma labels_2 : univ.filter (fun j : Fin 49 => 2 ∣ j.val + 1) = {1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47} := by decide +kernel
private lemma Sx_2 (q : Equiv.Perm (Fin 49)) : Sx q 2 = X (q 1) + X (q 3) + X (q 5) + X (q 7) + X (q 9) + X (q 11) + X (q 13) + X (q 15) + X (q 17) + X (q 19) + X (q 21) + X (q 23) + X (q 25) + X (q 27) + X (q 29) + X (q 31) + X (q 33) + X (q 35) + X (q 37) + X (q 39) + X (q 41) + X (q 43) + X (q 45) + X (q 47) := by
  unfold Sx; rw [labels_2]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_2 (q : Equiv.Perm (Fin 49)) : Sy q 2 = Y (q 1) + Y (q 3) + Y (q 5) + Y (q 7) + Y (q 9) + Y (q 11) + Y (q 13) + Y (q 15) + Y (q 17) + Y (q 19) + Y (q 21) + Y (q 23) + Y (q 25) + Y (q 27) + Y (q 29) + Y (q 31) + Y (q 33) + Y (q 35) + Y (q 37) + Y (q 39) + Y (q 41) + Y (q 43) + Y (q 45) + Y (q 47) := by
  unfold Sy; rw [labels_2]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_3 : univ.filter (fun j : Fin 49 => 3 ∣ j.val + 1) = {2, 5, 8, 11, 14, 17, 20, 23, 26, 29, 32, 35, 38, 41, 44, 47} := by decide +kernel
private lemma Sx_3 (q : Equiv.Perm (Fin 49)) : Sx q 3 = X (q 2) + X (q 5) + X (q 8) + X (q 11) + X (q 14) + X (q 17) + X (q 20) + X (q 23) + X (q 26) + X (q 29) + X (q 32) + X (q 35) + X (q 38) + X (q 41) + X (q 44) + X (q 47) := by
  unfold Sx; rw [labels_3]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_3 (q : Equiv.Perm (Fin 49)) : Sy q 3 = Y (q 2) + Y (q 5) + Y (q 8) + Y (q 11) + Y (q 14) + Y (q 17) + Y (q 20) + Y (q 23) + Y (q 26) + Y (q 29) + Y (q 32) + Y (q 35) + Y (q 38) + Y (q 41) + Y (q 44) + Y (q 47) := by
  unfold Sy; rw [labels_3]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_4 : univ.filter (fun j : Fin 49 => 4 ∣ j.val + 1) = {3, 7, 11, 15, 19, 23, 27, 31, 35, 39, 43, 47} := by decide +kernel
private lemma Sx_4 (q : Equiv.Perm (Fin 49)) : Sx q 4 = X (q 3) + X (q 7) + X (q 11) + X (q 15) + X (q 19) + X (q 23) + X (q 27) + X (q 31) + X (q 35) + X (q 39) + X (q 43) + X (q 47) := by
  unfold Sx; rw [labels_4]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_4 (q : Equiv.Perm (Fin 49)) : Sy q 4 = Y (q 3) + Y (q 7) + Y (q 11) + Y (q 15) + Y (q 19) + Y (q 23) + Y (q 27) + Y (q 31) + Y (q 35) + Y (q 39) + Y (q 43) + Y (q 47) := by
  unfold Sy; rw [labels_4]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_5 : univ.filter (fun j : Fin 49 => 5 ∣ j.val + 1) = {4, 9, 14, 19, 24, 29, 34, 39, 44} := by decide +kernel
private lemma Sx_5 (q : Equiv.Perm (Fin 49)) : Sx q 5 = X (q 4) + X (q 9) + X (q 14) + X (q 19) + X (q 24) + X (q 29) + X (q 34) + X (q 39) + X (q 44) := by
  unfold Sx; rw [labels_5]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_5 (q : Equiv.Perm (Fin 49)) : Sy q 5 = Y (q 4) + Y (q 9) + Y (q 14) + Y (q 19) + Y (q 24) + Y (q 29) + Y (q 34) + Y (q 39) + Y (q 44) := by
  unfold Sy; rw [labels_5]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_6 : univ.filter (fun j : Fin 49 => 6 ∣ j.val + 1) = {5, 11, 17, 23, 29, 35, 41, 47} := by decide +kernel
private lemma Sx_6 (q : Equiv.Perm (Fin 49)) : Sx q 6 = X (q 5) + X (q 11) + X (q 17) + X (q 23) + X (q 29) + X (q 35) + X (q 41) + X (q 47) := by
  unfold Sx; rw [labels_6]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_6 (q : Equiv.Perm (Fin 49)) : Sy q 6 = Y (q 5) + Y (q 11) + Y (q 17) + Y (q 23) + Y (q 29) + Y (q 35) + Y (q 41) + Y (q 47) := by
  unfold Sy; rw [labels_6]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_7 : univ.filter (fun j : Fin 49 => 7 ∣ j.val + 1) = {6, 13, 20, 27, 34, 41, 48} := by decide +kernel
private lemma Sx_7 (q : Equiv.Perm (Fin 49)) : Sx q 7 = X (q 6) + X (q 13) + X (q 20) + X (q 27) + X (q 34) + X (q 41) + X (q 48) := by
  unfold Sx; rw [labels_7]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_7 (q : Equiv.Perm (Fin 49)) : Sy q 7 = Y (q 6) + Y (q 13) + Y (q 20) + Y (q 27) + Y (q 34) + Y (q 41) + Y (q 48) := by
  unfold Sy; rw [labels_7]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_8 : univ.filter (fun j : Fin 49 => 8 ∣ j.val + 1) = {7, 15, 23, 31, 39, 47} := by decide +kernel
private lemma Sx_8 (q : Equiv.Perm (Fin 49)) : Sx q 8 = X (q 7) + X (q 15) + X (q 23) + X (q 31) + X (q 39) + X (q 47) := by
  unfold Sx; rw [labels_8]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_8 (q : Equiv.Perm (Fin 49)) : Sy q 8 = Y (q 7) + Y (q 15) + Y (q 23) + Y (q 31) + Y (q 39) + Y (q 47) := by
  unfold Sy; rw [labels_8]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_9 : univ.filter (fun j : Fin 49 => 9 ∣ j.val + 1) = {8, 17, 26, 35, 44} := by decide +kernel
private lemma Sx_9 (q : Equiv.Perm (Fin 49)) : Sx q 9 = X (q 8) + X (q 17) + X (q 26) + X (q 35) + X (q 44) := by
  unfold Sx; rw [labels_9]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_9 (q : Equiv.Perm (Fin 49)) : Sy q 9 = Y (q 8) + Y (q 17) + Y (q 26) + Y (q 35) + Y (q 44) := by
  unfold Sy; rw [labels_9]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_10 : univ.filter (fun j : Fin 49 => 10 ∣ j.val + 1) = {9, 19, 29, 39} := by decide +kernel
private lemma Sx_10 (q : Equiv.Perm (Fin 49)) : Sx q 10 = X (q 9) + X (q 19) + X (q 29) + X (q 39) := by
  unfold Sx; rw [labels_10]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_10 (q : Equiv.Perm (Fin 49)) : Sy q 10 = Y (q 9) + Y (q 19) + Y (q 29) + Y (q 39) := by
  unfold Sy; rw [labels_10]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_11 : univ.filter (fun j : Fin 49 => 11 ∣ j.val + 1) = {10, 21, 32, 43} := by decide +kernel
private lemma Sx_11 (q : Equiv.Perm (Fin 49)) : Sx q 11 = X (q 10) + X (q 21) + X (q 32) + X (q 43) := by
  unfold Sx; rw [labels_11]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_11 (q : Equiv.Perm (Fin 49)) : Sy q 11 = Y (q 10) + Y (q 21) + Y (q 32) + Y (q 43) := by
  unfold Sy; rw [labels_11]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_12 : univ.filter (fun j : Fin 49 => 12 ∣ j.val + 1) = {11, 23, 35, 47} := by decide +kernel
private lemma Sx_12 (q : Equiv.Perm (Fin 49)) : Sx q 12 = X (q 11) + X (q 23) + X (q 35) + X (q 47) := by
  unfold Sx; rw [labels_12]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_12 (q : Equiv.Perm (Fin 49)) : Sy q 12 = Y (q 11) + Y (q 23) + Y (q 35) + Y (q 47) := by
  unfold Sy; rw [labels_12]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_13 : univ.filter (fun j : Fin 49 => 13 ∣ j.val + 1) = {12, 25, 38} := by decide +kernel
private lemma Sx_13 (q : Equiv.Perm (Fin 49)) : Sx q 13 = X (q 12) + X (q 25) + X (q 38) := by
  unfold Sx; rw [labels_13]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_13 (q : Equiv.Perm (Fin 49)) : Sy q 13 = Y (q 12) + Y (q 25) + Y (q 38) := by
  unfold Sy; rw [labels_13]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_14 : univ.filter (fun j : Fin 49 => 14 ∣ j.val + 1) = {13, 27, 41} := by decide +kernel
private lemma Sx_14 (q : Equiv.Perm (Fin 49)) : Sx q 14 = X (q 13) + X (q 27) + X (q 41) := by
  unfold Sx; rw [labels_14]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_14 (q : Equiv.Perm (Fin 49)) : Sy q 14 = Y (q 13) + Y (q 27) + Y (q 41) := by
  unfold Sy; rw [labels_14]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_15 : univ.filter (fun j : Fin 49 => 15 ∣ j.val + 1) = {14, 29, 44} := by decide +kernel
private lemma Sx_15 (q : Equiv.Perm (Fin 49)) : Sx q 15 = X (q 14) + X (q 29) + X (q 44) := by
  unfold Sx; rw [labels_15]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_15 (q : Equiv.Perm (Fin 49)) : Sy q 15 = Y (q 14) + Y (q 29) + Y (q 44) := by
  unfold Sy; rw [labels_15]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_16 : univ.filter (fun j : Fin 49 => 16 ∣ j.val + 1) = {15, 31, 47} := by decide +kernel
private lemma Sx_16 (q : Equiv.Perm (Fin 49)) : Sx q 16 = X (q 15) + X (q 31) + X (q 47) := by
  unfold Sx; rw [labels_16]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma Sy_16 (q : Equiv.Perm (Fin 49)) : Sy q 16 = Y (q 15) + Y (q 31) + Y (q 47) := by
  unfold Sy; rw [labels_16]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel
private lemma labels_17 : univ.filter (fun j : Fin 49 => 17 ∣ j.val + 1) = {16, 33} := by decide +kernel
private lemma Sx_17 (q : Equiv.Perm (Fin 49)) : Sx q 17 = X (q 16) + X (q 33) := by
  unfold Sx; rw [labels_17]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_17 (q : Equiv.Perm (Fin 49)) : Sy q 17 = Y (q 16) + Y (q 33) := by
  unfold Sy; rw [labels_17]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_18 : univ.filter (fun j : Fin 49 => 18 ∣ j.val + 1) = {17, 35} := by decide +kernel
private lemma Sx_18 (q : Equiv.Perm (Fin 49)) : Sx q 18 = X (q 17) + X (q 35) := by
  unfold Sx; rw [labels_18]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_18 (q : Equiv.Perm (Fin 49)) : Sy q 18 = Y (q 17) + Y (q 35) := by
  unfold Sy; rw [labels_18]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_19 : univ.filter (fun j : Fin 49 => 19 ∣ j.val + 1) = {18, 37} := by decide +kernel
private lemma Sx_19 (q : Equiv.Perm (Fin 49)) : Sx q 19 = X (q 18) + X (q 37) := by
  unfold Sx; rw [labels_19]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_19 (q : Equiv.Perm (Fin 49)) : Sy q 19 = Y (q 18) + Y (q 37) := by
  unfold Sy; rw [labels_19]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_20 : univ.filter (fun j : Fin 49 => 20 ∣ j.val + 1) = {19, 39} := by decide +kernel
private lemma Sx_20 (q : Equiv.Perm (Fin 49)) : Sx q 20 = X (q 19) + X (q 39) := by
  unfold Sx; rw [labels_20]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_20 (q : Equiv.Perm (Fin 49)) : Sy q 20 = Y (q 19) + Y (q 39) := by
  unfold Sy; rw [labels_20]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_21 : univ.filter (fun j : Fin 49 => 21 ∣ j.val + 1) = {20, 41} := by decide +kernel
private lemma Sx_21 (q : Equiv.Perm (Fin 49)) : Sx q 21 = X (q 20) + X (q 41) := by
  unfold Sx; rw [labels_21]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_21 (q : Equiv.Perm (Fin 49)) : Sy q 21 = Y (q 20) + Y (q 41) := by
  unfold Sy; rw [labels_21]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_22 : univ.filter (fun j : Fin 49 => 22 ∣ j.val + 1) = {21, 43} := by decide +kernel
private lemma Sx_22 (q : Equiv.Perm (Fin 49)) : Sx q 22 = X (q 21) + X (q 43) := by
  unfold Sx; rw [labels_22]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_22 (q : Equiv.Perm (Fin 49)) : Sy q 22 = Y (q 21) + Y (q 43) := by
  unfold Sy; rw [labels_22]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_23 : univ.filter (fun j : Fin 49 => 23 ∣ j.val + 1) = {22, 45} := by decide +kernel
private lemma Sx_23 (q : Equiv.Perm (Fin 49)) : Sx q 23 = X (q 22) + X (q 45) := by
  unfold Sx; rw [labels_23]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_23 (q : Equiv.Perm (Fin 49)) : Sy q 23 = Y (q 22) + Y (q 45) := by
  unfold Sy; rw [labels_23]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma labels_24 : univ.filter (fun j : Fin 49 => 24 ∣ j.val + 1) = {23, 47} := by decide +kernel
private lemma Sx_24 (q : Equiv.Perm (Fin 49)) : Sx q 24 = X (q 23) + X (q 47) := by
  unfold Sx; rw [labels_24]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Sy_24 (q : Equiv.Perm (Fin 49)) : Sy q 24 = Y (q 23) + Y (q 47) := by
  unfold Sy; rw [labels_24]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
private lemma Xf_0 : X 0 = -6 := by decide
private lemma Yf_0 : Y 0 = -6 := by decide
private lemma Xf_1 : X 1 = -6 := by decide
private lemma Yf_1 : Y 1 = -4 := by decide
private lemma Xf_2 : X 2 = -6 := by decide
private lemma Yf_2 : Y 2 = -2 := by decide
private lemma Xf_3 : X 3 = -6 := by decide
private lemma Yf_3 : Y 3 = 0 := by decide
private lemma Xf_4 : X 4 = -6 := by decide
private lemma Yf_4 : Y 4 = 2 := by decide
private lemma Xf_5 : X 5 = -6 := by decide
private lemma Yf_5 : Y 5 = 4 := by decide
private lemma Xf_6 : X 6 = -6 := by decide
private lemma Yf_6 : Y 6 = 6 := by decide
private lemma Xf_7 : X 7 = -4 := by decide
private lemma Yf_7 : Y 7 = -6 := by decide
private lemma Xf_8 : X 8 = -4 := by decide
private lemma Yf_8 : Y 8 = -4 := by decide
private lemma Xf_9 : X 9 = -4 := by decide
private lemma Yf_9 : Y 9 = -2 := by decide
private lemma Xf_10 : X 10 = -4 := by decide
private lemma Yf_10 : Y 10 = 0 := by decide
private lemma Xf_11 : X 11 = -4 := by decide
private lemma Yf_11 : Y 11 = 2 := by decide
private lemma Xf_12 : X 12 = -4 := by decide
private lemma Yf_12 : Y 12 = 4 := by decide
private lemma Xf_13 : X 13 = -4 := by decide
private lemma Yf_13 : Y 13 = 6 := by decide
private lemma Xf_14 : X 14 = -2 := by decide
private lemma Yf_14 : Y 14 = -6 := by decide
private lemma Xf_15 : X 15 = -2 := by decide
private lemma Yf_15 : Y 15 = -4 := by decide
private lemma Xf_16 : X 16 = -2 := by decide
private lemma Yf_16 : Y 16 = -2 := by decide
private lemma Xf_17 : X 17 = -2 := by decide
private lemma Yf_17 : Y 17 = 0 := by decide
private lemma Xf_18 : X 18 = -2 := by decide
private lemma Yf_18 : Y 18 = 2 := by decide
private lemma Xf_19 : X 19 = -2 := by decide
private lemma Yf_19 : Y 19 = 4 := by decide
private lemma Xf_20 : X 20 = -2 := by decide
private lemma Yf_20 : Y 20 = 6 := by decide
private lemma Xf_21 : X 21 = 0 := by decide
private lemma Yf_21 : Y 21 = -6 := by decide
private lemma Xf_22 : X 22 = 0 := by decide
private lemma Yf_22 : Y 22 = -4 := by decide
private lemma Xf_23 : X 23 = 0 := by decide
private lemma Yf_23 : Y 23 = -2 := by decide
private lemma Xf_24 : X 24 = 0 := by decide
private lemma Yf_24 : Y 24 = 0 := by decide
private lemma Xf_25 : X 25 = 0 := by decide
private lemma Yf_25 : Y 25 = 2 := by decide
private lemma Xf_26 : X 26 = 0 := by decide
private lemma Yf_26 : Y 26 = 4 := by decide
private lemma Xf_27 : X 27 = 0 := by decide
private lemma Yf_27 : Y 27 = 6 := by decide
private lemma Xf_28 : X 28 = 2 := by decide
private lemma Yf_28 : Y 28 = -6 := by decide
private lemma Xf_29 : X 29 = 2 := by decide
private lemma Yf_29 : Y 29 = -4 := by decide
private lemma Xf_30 : X 30 = 2 := by decide
private lemma Yf_30 : Y 30 = -2 := by decide
private lemma Xf_31 : X 31 = 2 := by decide
private lemma Yf_31 : Y 31 = 0 := by decide
private lemma Xf_32 : X 32 = 2 := by decide
private lemma Yf_32 : Y 32 = 2 := by decide
private lemma Xf_33 : X 33 = 2 := by decide
private lemma Yf_33 : Y 33 = 4 := by decide
private lemma Xf_34 : X 34 = 2 := by decide
private lemma Yf_34 : Y 34 = 6 := by decide
private lemma Xf_35 : X 35 = 4 := by decide
private lemma Yf_35 : Y 35 = -6 := by decide
private lemma Xf_36 : X 36 = 4 := by decide
private lemma Yf_36 : Y 36 = -4 := by decide
private lemma Xf_37 : X 37 = 4 := by decide
private lemma Yf_37 : Y 37 = -2 := by decide
private lemma Xf_38 : X 38 = 4 := by decide
private lemma Yf_38 : Y 38 = 0 := by decide
private lemma Xf_39 : X 39 = 4 := by decide
private lemma Yf_39 : Y 39 = 2 := by decide
private lemma Xf_40 : X 40 = 4 := by decide
private lemma Yf_40 : Y 40 = 4 := by decide
private lemma Xf_41 : X 41 = 4 := by decide
private lemma Yf_41 : Y 41 = 6 := by decide
private lemma Xf_42 : X 42 = 6 := by decide
private lemma Yf_42 : Y 42 = -6 := by decide
private lemma Xf_43 : X 43 = 6 := by decide
private lemma Yf_43 : Y 43 = -4 := by decide
private lemma Xf_44 : X 44 = 6 := by decide
private lemma Yf_44 : Y 44 = -2 := by decide
private lemma Xf_45 : X 45 = 6 := by decide
private lemma Yf_45 : Y 45 = 0 := by decide
private lemma Xf_46 : X 46 = 6 := by decide
private lemma Yf_46 : Y 46 = 2 := by decide
private lemma Xf_47 : X 47 = 6 := by decide
private lemma Yf_47 : Y 47 = 4 := by decide
private lemma Xf_48 : X 48 = 6 := by decide
private lemma Yf_48 : Y 48 = 6 := by decide

namespace L0
private def U : Fin 49 → ℤ := f49 (f7 (-6483) (-3411) (-2779) 3023 0 0 353) (f7 77440 1 64000 188 133952 (-1367) 1) (f7 1 1 (-4435) 135616 (-2131) 137280 122304) (f7 85120 722 231552 (-2429) 6736 20081 130624) (f7 (-6483) 163904 (-6483) 1 1 6261 17687) (f7 233856 (-6483) 6517 1 157248 (-6483) 236160) (f7 (-6483) 100480 142272 10064 (-6483) 259200 1)
private def V : Fin 49 → ℤ := f49 (f7 0 0 63714 55605 63627 0 0) (f7 0 48467 28691 22762 28363 48373 0) (f7 0 28691 12755 9619 12755 28575 64597) (f7 55920 23060 9619 6483 9619 23237 56534) (f7 0 29120 12755 9619 12755 29003 0) (f7 0 0 29331 23402 29003 49013 0) (f7 0 0 65955 58293 67181 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 6150 3846 2054 0 0) (f7 0 (-4552) 5258 3078 (-8209) 6 0) (f7 0 5258 3466 (-28520) (-22064) (-10683) (-1018)) (f7 6282 3978 2186 (-33092) 138 (-118) (-1687)) (f7 0 3210 1418 138 (-630) (-8992) 0) (f7 0 0 (-10088) (-13054) (-1299) (-1874) 0) (f7 0 0 0 (-1234) (-1555) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 33057 31265 29666 0 0) (f7 0 34081 15308 29985 28705 27618 0) (f7 0 32871 1781 (-2955) 27937 16929 26594) (f7 33895 31591 29799 (-7527) (-1071) 13536 25926) (f7 0 30823 29031 (-835) 5621 16573 0) (f7 0 0 17525 14559 17525 23691 0) (f7 0 0 27613 26379 26058 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 1092 873 975 0 0) (f7 0 655 0 (-218) 0 538 0) (f7 0 0 (-5712) (-873) (-655) 0 (-933)) (f7 795 (-218) (-9386) (-13346) (-873) (-218) 320) (f7 0 (-515) (-734) (-873) (-655) 0 0) (f7 0 0 (-952) (-734) (-196) 460 0) (f7 0 0 (-734) (-952) (-2729) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 772 554 772 0 0) (f7 0 335 (-320) (-538) (-320) 218 0) (f7 0 (-320) (-975) (-9649) (-975) (-320) (-218)) (f7 475 (-538) (-9706) (-13666) (-1193) (-538) 0) (f7 0 (-835) (-1054) (-1193) (-975) (-320) 0) (f7 0 0 (-1272) (-1054) (-515) 140 0) (f7 0 0 (-1054) (-1272) (-1054) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 (-6942) (-4528) (-6854) 0 0) (f7 0 (-1031) (-391) (-165) 475 (-2992) 0) (f7 0 (-391) 249 (-4111) (-1551) 0 (-640)) (f7 (-4844) (-464) (-391) (-6671) 0 (-640) (-5458)) (f7 0 (-827) (-399) (-4111) (-1551) (-710) 0) (f7 0 0 (-1039) (-805) (-710) (-1350) 0) (f7 0 0 (-1287) (-1445) (-1350) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 1350 1445 1287 0 0) (f7 0 1350 710 805 1039 1467 0) (f7 0 710 (-9594) 1039 399 827 1467) (f7 1280 640 0 (-18874) 391 464 1104) (f7 0 0 (-9424) 391 (-9409) 391 0) (f7 0 0 (-475) 165 391 1031 0) (f7 0 0 165 805 1031 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 1920 1536 1920 0 0) (f7 0 4992 3840 3456 3840 4992 0) (f7 0 7680 6528 6144 6528 7680 9600) (f7 13056 11136 9984 9600 9984 11136 13056) (f7 0 15360 14208 13824 14208 15360 0) (f7 0 0 19200 18816 19200 20352 0) (f7 0 0 24960 24576 24960 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 25600 25088 25600 0 0) (f7 0 20480 18944 18432 18944 20480 0) (f7 0 14848 13312 12800 13312 14848 17408) (f7 12800 10240 8704 8192 8704 10240 12800) (f7 0 6656 5120 4608 5120 6656 0) (f7 0 0 2560 2048 2560 4096 0) (f7 0 0 1024 512 1024 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 567 7680 6144 0 0) (f7 0 8192 (-9883) 4096 3584 3072 0) (f7 0 (-13866) 3072 1536 1024 1536 2048) (f7 7680 (-16198) (-29006) 0 (-512) (-12935) 1536) (f7 0 3584 1024 (-27050) (-1024) (-512) 0) (f7 0 0 512 0 (-8277) 0 0) (f7 0 0 0 (-512) 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 9728 2976 5632 0 0) (f7 0 (-3341) 7168 4608 3072 2560 0) (f7 0 7168 4608 3072 (-21877) 1024 1536) (f7 8192 (-16710) (-29518) 1536 1024 512 1024) (f7 0 3072 (-22570) 1024 512 1024 0) (f7 0 0 0 (-512) 0 1536 0) (f7 0 0 (-512) (-1024) (-512) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 (-7439) 1386 2410 0 0) (f7 0 640 1664 2410 1992 0 0) (f7 0 1664 2688 0 2805 1781 0) (f7 (-4829) 2259 0 0 0 1935 0) (f7 0 1235 2048 3072 2376 1352 0) (f7 0 0 1024 2048 1352 968 0) (f7 0 0 0 0 0 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 (-2775) (-1024) 0 0 0) (f7 0 (-968) (-1352) (-2048) (-1024) (-211) 0) (f7 0 (-1352) (-5576) (-9160) (-2048) (-1235) (-211)) (f7 (-1701) (-1935) (-9160) (-2048) (-9160) (-2259) (-1235)) (f7 0 (-1781) (-5576) (-9160) (-5576) (-1664) 0) (f7 0 0 (-1992) (-2410) (-1664) (-640) 0) (f7 0 0 (-2410) (-1386) (-6242) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 (-7183) (-22) (-184) 0 0) (f7 0 (-512) 640 1130 968 (-2721) 0) (f7 0 640 1152 (-2048) 1909 757 (-8066)) (f7 (-4829) 1152 0 (-4352) 2304 655 (-347)) (f7 0 211 1152 2304 1152 328 0) (f7 0 0 0 490 328 (-824) 0) (f7 0 0 (-9424) (-7201) (-10650) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 824 662 1152 0 0) (f7 0 824 (-328) (-1152) 0 941 0) (f7 0 (-328) (-1152) (-9160) (-5320) (-211) 941) (f7 347 (-1152) (-2304) (-13000) 0 (-1152) 0) (f7 0 (-757) (-1909) (-757) (-5320) (-640) 0) (f7 0 0 (-968) (-1130) (-640) 512 0) (f7 0 0 184 22 (-3938) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 1349 (-59) (-4829) 0 0) (f7 0 (-1061) 347 1349 675 2083 0) (f7 0 347 (-1573) (-4389) (-1573) 675 0) (f7 (-3074) 614 2757 (-7205) 2757 0 (-3688)) (f7 0 (-59) 1349 (-4389) 1349 35 0) (f7 0 0 (-293) (-315) 35 (-2118) 0) (f7 0 0 (-1701) (-5446) (-8383) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 1373 1723 1701 0 0) (f7 0 1373 (-35) 315 59 1467 0) (f7 0 (-35) (-1349) (-12195) (-1349) 59 1467) (f7 1408 (-3172) (-2757) (-16547) (-12195) (-1349) 794) (f7 0 (-675) (-7843) 59 (-7843) (-347) 0) (f7 0 0 (-675) (-3514) (-347) 1061 0) (f7 0 0 733 59 (-2365) 0 0)
private def a0 : Fin 7 → ℤ := f7 107 128 (-595) 939 1728 2773 4075
private def a1 : Fin 7 → ℤ := f7 960 853 619 640 533 427 320
private def a2 : Fin 7 → ℤ := f7 213 107 0 (-107) (-213) (-320) (-427)
private def a3 : Fin 7 → ℤ := f7 533 427 320 213 107 0 (-107)
private def a4 : Fin 7 → ℤ := f7 (-107) (-213) (-663) (-427) (-533) (-640) (-747)
private def a5 : Fin 7 → ℤ := f7 107 0 (-107) (-213) (-320) (-427) (-533)
private def a6 : Fin 7 → ℤ := f7 640 533 427 320 213 107 0
private def b0 : Fin 7 → ℤ := f7 16688 15529 14625 13978 13587 13451 13572
private def b1 : Fin 7 → ℤ := f7 30 22 15 7 0 (-7) (-15)
private def b2 : Fin 7 → ℤ := f7 37 30 22 15 7 0 (-7)
private def b3 : Fin 7 → ℤ := f7 37 30 22 15 7 0 (-7)
private def b4 : Fin 7 → ℤ := f7 (-12299) (-12307) (-12314) (-12321) (-12329) (-12336) (-12344)
private def b5 : Fin 7 → ℤ := f7 12329 12321 12314 12307 12299 12292 12284
private def b6 : Fin 7 → ℤ := f7 0 (-7) (-15) (-22) (-30) (-37) (-45)
private def a7 : Fin 7 → ℤ := f7 8004 7573 7142 6955 7099 7438 7007
private def a8 : Fin 7 → ℤ := f7 1028 597 166 (-21) 123 462 31
private def a9 : Fin 7 → ℤ := f7 (-172) (-107) (-128) (-107) (-43) (-64) (-85)
private def a10 : Fin 7 → ℤ := f7 21 0 (-21) (-1235) (-64) (-43) 21
private def a11 : Fin 7 → ℤ := f7 (-107) (-85) (-64) (-85) (-107) (-85) (-21)
private def a12 : Fin 7 → ℤ := f7 21 0 21 85 64 43 21
private def a13 : Fin 7 → ℤ := f7 21 0 (-21) (-43) (-21) 43 21
private def b7 : Fin 7 → ℤ := f7 336 0 0 0 0 241 241
private def b8 : Fin 7 → ℤ := f7 208 (-128) (-128) (-128) (-128) 113 113
private def b9 : Fin 7 → ℤ := f7 (-213) (-100) (-113) 0 (-98) (-211) (-310)
private def b10 : Fin 7 → ℤ := f7 280 182 83 (-15) 98 0 (-113)
private def b11 : Fin 7 → ℤ := f7 (-423) (-521) (-408) (-506) (-620) (-733) (-846)
private def b12 : Fin 7 → ℤ := f7 295 182 98 211 98 0 (-98)
private def b13 : Fin 7 → ℤ := f7 393 280 167 83 (-15) 98 0
private def a14 : Fin 7 → ℤ := f7 22497 22461 26644 26608 26572 26772 26973
private def a15 : Fin 7 → ℤ := f7 (-5797) (-4111) 72 36 0 200 401
private def a16 : Fin 7 → ℤ := f7 (-2554) (-345) (-145) (-273) (-145) (-17) (-5242)
private def b14 : Fin 7 → ℤ := f7 (-456) (-328) (-128) 0 200 328 529
private def b15 : Fin 7 → ℤ := f7 (-14523) (-857) (-657) (-529) (-328) (-200) 0
private def b16 : Fin 7 → ℤ := f7 (-657) (-529) (-328) (-200) 0 128 (-512)
private def a17 : Fin 7 → ℤ := f7 621 211 193 0 (-236) (-429) (-6200)
private def a18 : Fin 7 → ℤ := f7 19660 19250 10824 8134 18629 18610 18200
private def a19 : Fin 7 → ℤ := f7 1007 814 579 386 150 (-43) (-236)
private def a20 : Fin 7 → ℤ := f7 (-85) 621 429 236 0 (-193) (-1842)
private def b17 : Fin 7 → ℤ := f7 (-339) (-117) (-135) (-30) 193 0 397
private def b18 : Fin 7 → ℤ := f7 (-503) (-397) (-174) (-193) (-87) (-4519) 117
private def b19 : Fin 7 → ℤ := f7 (-328) (-223) 0 (-19) 204 310 291
private def b20 : Fin 7 → ℤ := f7 (-223) 0 (-19) 87 310 117 (-551)
private def a21 : Fin 7 → ℤ := f7 0 0 0 0 (-15913) 0 0
private def a22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b21 : Fin 7 → ℤ := f7 0 (-4217) 0 0 0 0 (-19)
private def b22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a25 : Fin 7 → ℤ := f7 (-448) (-474) 460 358 102 0 934
private def a26 : Fin 7 → ℤ := f7 (-1126) (-192) (-448) (-550) (-806) (-832) (-934)
private def a27 : Fin 7 → ℤ := f7 666 640 384 282 26 0 (-102)
private def a28 : Fin 7 → ℤ := f7 (-384) (-640) (-896) (-768) (-1024) (-1126) (-1382)
private def b25 : Fin 7 → ℤ := f7 22957 22796 22841 22097 21841 19901 21724
private def b26 : Fin 7 → ℤ := f7 (-737) (-750) (-854) (-810) (-971) (-927) (-1670)
private def b27 : Fin 7 → ℤ := f7 860 904 528 787 626 671 (-5427)
private def b28 : Fin 7 → ℤ := f7 256 (-488) (-744) (-744) (-861) (-816) (-978)
private def a29 : Fin 7 → ℤ := f7 712 586 293 0 (-126) (-54) (-180)
private def a30 : Fin 7 → ℤ := f7 892 766 473 180 54 126 0
private def a31 : Fin 7 → ℤ := f7 11065 10771 10003 10352 9584 10298 9017
private def b29 : Fin 7 → ℤ := f7 (-95) 67 (-111) (-221) (-382) (-109) 0
private def b30 : Fin 7 → ℤ := f7 (-52) (-161) (-339) (-449) (-339) (-67) (-228)
private def b31 : Fin 7 → ℤ := f7 449 (-141) 161 0 161 382 273
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a16 (xIdx s) + b16 (yIdx s)
  | 4 => a26 (xIdx s) + b26 (yIdx s)
  | 5 => a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a17 (xIdx s) + a22 (xIdx s) + b17 (yIdx s) + b22 (yIdx s)
  | 8 => m2 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 10 => m4 s
  | 12 => a29 (xIdx s) + b29 (yIdx s)
  | 13 => m6 s + a18 (xIdx s) + a21 (xIdx s) + b18 (yIdx s) + b21 (yIdx s)
  | 14 => m7 s + a3 (xIdx s) + a11 (xIdx s) + a25 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b25 (yIdx s)
  | 15 => m0 s + m8 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m10 s
  | 18 => m12 s
  | 22 => m14 s
  | 24 => a27 (xIdx s) + b27 (yIdx s)
  | 25 => a30 (xIdx s) + b30 (yIdx s)
  | 26 => m3 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m1 s + m9 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => m5 s + a5 (xIdx s) + a12 (xIdx s) + b5 (yIdx s) + b12 (yIdx s)
  | 33 => m11 s
  | 34 => a19 (xIdx s) + a23 (xIdx s) + a28 (xIdx s) + b19 (yIdx s) + b23 (yIdx s) + b28 (yIdx s)
  | 37 => m13 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a31 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b31 (yIdx s)
  | 45 => m15 s
  | 48 => a20 (xIdx s) + a24 (xIdx s) + b20 (yIdx s) + b24 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 7 && i.val != 9 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 28 && s.val != 36 && s.val != 35 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 34 && s.val != 48 && s.val != 41 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 14 && s.val != 7 && s.val != 0
private def okP (_ _ : Fin 49) : Bool := true
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 64 * ((-4 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 24784 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 54 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ -928 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 160 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 96 * ((10 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m7 s0 - 128 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 128 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 512 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun s => 32 * s ^ 2), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun s => 26 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 5 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-4), fun _ => 0), (26, a8, 0, fun s => 41 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 5 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 7445 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun _ => 0), (3, a16, 8, fun s => 32 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 26572 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a17, 4, fun _ => 0), (13, a18, 0, fun _ => 0), (34, a19, 0, fun _ => 0), (48, a20, 0, fun s => 58 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 20050 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a21, 10, fun _ => 0), (6, a22, (-6), fun _ => 0), (34, a23, 0, fun _ => 0), (48, a24, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a25, (-8), fun _ => 0), (4, a26, 4, fun _ => 0), (24, a27, 0, fun _ => 0), (34, a28, 0, fun s => 64 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a29, 0, fun _ => 0), (25, a30, 0, fun _ => 0), (38, a31, 0, fun s => 192 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 11065 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun s => 32 * s ^ 2), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun s => 1 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 13450 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-4), fun _ => 0), (26, b8, 0, fun s => 28 * s ^ 2), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 28 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 4 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun _ => 0), (3, b16, 0, fun s => 32 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ -127 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b17, 4, fun _ => 0), (13, b18, 0, fun _ => 0), (34, b19, 0, fun _ => 0), (48, b20, 0, fun s => 55 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 3 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b21, 0, fun _ => 0), (6, b22, 4, fun _ => 0), (34, b23, 0, fun _ => 0), (48, b24, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b25, 0, fun _ => 0), (4, b26, (-4), fun _ => 0), (24, b27, 0, fun _ => 0), (34, b28, 0, fun s => 64 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 21842 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b29, 0, fun _ => 0), (25, b30, 0, fun _ => 0), (38, b31, 0, fun s => 192 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 2420715 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1116496 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq7 : q 7 = 28) (hq9 : q 9 = 36) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 34) (hq23 : q 23 = 48) (hq27 : q 27 = 41) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 14) (hq44 : q 44 = 7) (hq47 : q 47 = 0) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := fun _ => rfl
  have hlink : ∀ i : Fin 49, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk7 : i = 7
    · subst hk7; rw [hq7]; decide +kernel
    by_cases hk9 : i = 9
    · subst hk9; rw [hq9]; decide +kernel
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
    by_cases hk20 : i = 20
    · subst hk20; rw [hq20]; decide +kernel
    by_cases hk21 : i = 21
    · subst hk21; rw [hq21]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk27 : i = 27
    · subst hk27; rw [hq27]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk43 : i = 43
    · subst hk43; rw [hq43]; decide +kernel
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk7 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3537211 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_8 : (m0 (q 15) + m1 (q 31)) - 64 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 24784 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-4 + X (q 15) + X (q 31)) ^ 2 + (-10 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_28, Xf_48, Xf_1, Xf_0, Yf_28, Yf_48, Yf_1, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 54 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -928 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : (m4 (q 10) + m5 (q 32)) - 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 0 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (0 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_34, Xf_14, Yf_34, Yf_14]; try ring
    rw [heq]; linarith
  have h2d_14 : m6 (q 13) - 96 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_41, Xf_42, Yf_41, Yf_42]; linarith
  have h2d_15 : m7 (q 14) - 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m8 (q 15) + m9 (q 31)) - 128 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 512 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m10 (q 16) + m11 (q 33)) - 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m12 (q 18) + m13 (q 37)) - 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m14 (q 22) + m15 (q 45)) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (32 * Sx q 6 ^ 2 + 26 * Sx q 3 ^ 2) ≤ 5 := by
    convert chainVal_zero_le_dpList xq sx0 5 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (41 * Sx q 9 ^ 2 + 5 * Sx q 3 ^ 2) ≤ 7445 := by
    convert chainVal_zero_le_dpList xq sx1 7445 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 3)) - (32 * Sx q 4 ^ 2) ≤ 26572 := by
    convert chainVal_zero_le_dpList xq sx2 26572 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_28, Xf_35, Xf_47, Xf_48, Xf_41, Xf_6, Xf_1, Xf_14, Xf_0]; ring
  have hcx_3 : (a17 (xq 6) + a18 (xq 13) + a19 (xq 34) + a20 (xq 48)) - (58 * Sx q 7 ^ 2) ≤ 20050 := by
    convert chainVal_zero_le_dpList xq sx3 20050 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_5, Xf_41, Xf_42]; ring
  have hcx_4 : (a21 (xq 13) + a22 (xq 6) + a23 (xq 34) + a24 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a25 (xq 14) + a26 (xq 4) + a27 (xq 24) + a28 (xq 34)) - (64 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq19, hq29, hq39, hq44, Xf_36, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a29 (xq 12) + a30 (xq 25) + a31 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ 11065 := by
    convert chainVal_zero_le_dpList xq sx6 11065 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (32 * Sy q 6 ^ 2 + 1 * Sy q 3 ^ 2) ≤ 13450 := by
    convert chainVal_zero_le_dpList yq sy0 13450 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (28 * Sy q 9 ^ 2 + 28 * Sy q 3 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList yq sy1 4 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 3)) - (32 * Sy q 4 ^ 2) ≤ -127 := by
    convert chainVal_zero_le_dpList yq sy2 (-127) dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_28, Yf_35, Yf_47, Yf_48, Yf_41, Yf_6, Yf_1, Yf_14, Yf_0]; ring
  have hcy_3 : (b17 (yq 6) + b18 (yq 13) + b19 (yq 34) + b20 (yq 48)) - (55 * Sy q 7 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList yq sy3 3 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_5, Yf_41, Yf_42]; ring
  have hcy_4 : (b21 (yq 13) + b22 (yq 6) + b23 (yq 34) + b24 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b25 (yq 14) + b26 (yq 4) + b27 (yq 24) + b28 (yq 34)) - (64 * Sy q 5 ^ 2) ≤ 21842 := by
    convert chainVal_zero_le_dpList yq sy5 21842 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq19, hq29, hq39, hq44, Yf_36, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b29 (yq 12) + b30 (yq 25) + b31 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_36, Xf_47, Xf_13, Xf_1, Yf_36, Yf_47, Yf_13, Yf_1]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_21 : 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) = 48 := by
    rw [Sx_21, Sy_21, hq20, hq41, Xf_5, Xf_42, Yf_5, Yf_42]; decide +kernel
  have hz_22 : 10 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) = 0 := by
    rw [Sx_22, Sy_22, hq21, hq43, Xf_34, Xf_14, Yf_34, Yf_14]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 15) + m1 (q 31)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 10) + m5 (q 32)) + (m6 (q 13)) + (m7 (q 14)) + (m8 (q 15) + m9 (q 31)) + (m10 (q 16) + m11 (q 33)) + (m12 (q 18) + m13 (q 37)) + (m14 (q 22) + m15 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 3)) + (a17 (xq 6) + a18 (xq 13) + a19 (xq 34) + a20 (xq 48)) + (a21 (xq 13) + a22 (xq 6) + a23 (xq 34) + a24 (xq 48)) + (a25 (xq 14) + a26 (xq 4) + a27 (xq 24) + a28 (xq 34)) + (a29 (xq 12) + a30 (xq 25) + a31 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 3)) + (b17 (yq 6) + b18 (yq 13) + b19 (yq 34) + b20 (yq 48)) + (b21 (yq 13) + b22 (yq 6) + b23 (yq 34) + b24 (yq 48)) + (b25 (yq 14) + b26 (yq 4) + b27 (yq 24) + b28 (yq 34)) + (b29 (yq 12) + b30 (yq 25) + b31 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a16 (xq 3) + b16 (yq 3)) + (a26 (xq 4) + b26 (yq 4)) + (a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a17 (xq 6) + a22 (xq 6) + b17 (yq 6) + b22 (yq 6)) + 0 + (m2 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + 0 + (m4 (q 10)) + 0 + (a29 (xq 12) + b29 (yq 12)) + (m6 (q 13) + a18 (xq 13) + a21 (xq 13) + b18 (yq 13) + b21 (yq 13)) + (m7 (q 14) + a3 (xq 14) + a11 (xq 14) + a25 (xq 14) + b3 (yq 14) + b11 (yq 14) + b25 (yq 14)) + (m0 (q 15) + m8 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m10 (q 16)) + 0 + (m12 (q 18)) + 0 + 0 + 0 + (m14 (q 22)) + 0 + (a27 (xq 24) + b27 (yq 24)) + (a30 (xq 25) + b30 (yq 25)) + (m3 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m1 (q 31) + m9 (q 31) + a15 (xq 31) + b15 (yq 31)) + (m5 (q 32) + a5 (xq 32) + a12 (xq 32) + b5 (yq 32) + b12 (yq 32)) + (m11 (q 33)) + (a19 (xq 34) + a23 (xq 34) + a28 (xq 34) + b19 (yq 34) + b23 (yq 34) + b28 (yq 34)) + 0 + 0 + (m13 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a31 (xq 38) + b6 (yq 38) + b13 (yq 38) + b31 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m15 (q 45)) + 0 + 0 + (a20 (xq 48) + a24 (xq 48) + b20 (yq 48) + b24 (yq 48)) = _; abel
  have hbud : (64 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 54 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 96 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 128 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 32 * Sx q 6 ^ 2 + 26 * Sx q 3 ^ 2 + 41 * Sx q 9 ^ 2 + 5 * Sx q 3 ^ 2 + 32 * Sx q 4 ^ 2 + 58 * Sx q 7 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 32 * Sy q 6 ^ 2 + 1 * Sy q 3 ^ 2 + 28 * Sy q 9 ^ 2 + 28 * Sy q 3 ^ 2 + 32 * Sy q 4 ^ 2 + 55 * Sy q 7 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 1664 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_10, hz_12, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_8, h2d_9, h2d_11, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 (-5100) (-2028) 1 3399 0 0 0) (f7 69696 0 64000 1533 133952 0 0) (f7 (-1) 1 (-2965) 135616 (-1154) 137280 122304) (f7 85120 539 231552 18634 8712 8291 130624) (f7 (-5100) 163904 (-5100) 1 1 7306 0) (f7 233856 (-5100) 8055 11680 157248 (-5100) 236160) (f7 (-5100) 100480 142272 12762 (-5100) 259200 1413)
private def V : Fin 49 → ℤ := f49 (f7 0 0 62685 54630 62685 0 0) (f7 0 47410 27634 21634 27318 47539 0) (f7 0 27634 11372 8236 11372 27536 63051) (f7 0 21836 8236 5100 8236 21850 54729) (f7 62396 27644 11372 8236 11372 27546 0) (f7 0 0 27862 21862 27546 47322 0) (f7 0 0 63382 55748 64626 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 15453 13149 5302 0 0) (f7 0 16989 14173 11869 10077 8797 0) (f7 0 15872 13405 11101 9309 (-2925) 7261) (f7 0 14592 12800 10845 9053 7773 6686) (f7 6303 13312 11520 10240 9309 (-1429) 0) (f7 0 0 0 9472 0 8448 0) (f7 0 0 9689 8427 8129 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 31400 36594 35121 0 0) (f7 0 38898 36594 34802 33522 28439 0) (f7 0 37618 35314 1318 32242 31474 31025) (f7 0 36850 34546 (-3433) 31474 17630 30450) (f7 39380 36594 34290 4842 10286 21327 0) (f7 0 0 34516 20868 23764 30194 0) (f7 0 0 33454 32192 31894 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 3852 3292 3018 0 0) (f7 0 3304 2482 180 2197 2471 0) (f7 0 2482 1661 1387 1661 2197 1509) (f7 0 2209 (-7374) 1113 (-6776) 1923 2745) (f7 2474 1652 (-3388) 1387 1661 2197 0) (f7 0 0 1104 0 2200 2736 0) (f7 0 0 1378 1652 1926 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 2191 1632 1358 0 0) (f7 0 1643 822 548 536 810 0) (f7 0 822 0 (-274) 0 536 810) (f7 0 (-1323) (-274) (-548) (-274) 262 1084) (f7 813 (-9) (-283) (-274) 0 536 0) (f7 0 0 (-557) (-283) 539 1075 0) (f7 0 0 (-283) (-9) 265 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 (-1231) (-640) (-7258) 0 0) (f7 0 (-1231) (-591) 0 (-371) 51 0) (f7 0 (-591) 49 (-591) 49 (-589) (-1229)) (f7 0 (-585) (-591) (-6632) (-591) (-598) (-589)) (f7 (-1231) (-591) (-1231) (-591) (-1013) (-373) 0) (f7 0 0 (-593) (-611) (-373) (-1013) 0) (f7 0 0 (-1233) (-1251) (-1013) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 422 660 643 0 0) (f7 0 422 (-218) 20 3 640 0) (f7 0 (-218) 422 (-14751) 640 0 640) (f7 0 8 0 640 0 (-6) 634) (f7 638 (-2) (-640) 0 (-640) 0 0) (f7 0 0 (-220) (-591) 0 640 0) (f7 0 0 420 49 640 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 1920 1536 1920 0 0) (f7 0 4992 3840 3456 3840 4992 0) (f7 0 7680 6528 6144 6528 7680 9600) (f7 0 11136 9984 9600 9984 11136 13056) (f7 17280 15360 14208 13824 14208 15360 0) (f7 0 0 19200 18816 19200 20352 0) (f7 0 0 24960 24576 24960 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 25600 25088 25600 0 0) (f7 0 20480 18944 18432 18944 20480 0) (f7 0 14848 13312 12800 13312 14848 17408) (f7 0 10240 8704 8192 8704 10240 12800) (f7 9216 6656 5120 4608 5120 6656 0) (f7 0 0 2560 2048 2560 4096 0) (f7 0 0 1024 512 1024 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 (-5294) (-4336) 4541 0 0) (f7 0 6559 4036 (-16580) (-11388) 1514 0) (f7 0 4036 1514 (-31529) (-23789) 0 505) (f7 0 2523 (-33229) (-1514) (-29797) (-1514) 0) (f7 2523 0 (-26196) (-31181) (-2523) (-2018) 0) (f7 0 0 (-3027) (-15900) (-3027) (-3532) 0) (f7 0 0 (-3532) (-4036) (-3532) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 8577 6054 4541 0 0) (f7 0 8577 (-14141) (-15750) (-11069) 1514 0) (f7 0 (-16245) (-25714) 2018 505 0 505) (f7 0 (-19080) (-31211) 505 (-28454) (-505) 0) (f7 (-6791) (-15743) (-25202) (-2018) (-1514) (-1009) 0) (f7 0 0 (-13779) (-3532) (-3027) (-1514) 0) (f7 0 0 (-3532) (-4036) (-3532) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 (-7880) 1238 (-7879) 0 0) (f7 0 867 1251 2262 1567 2374 0) (f7 0 1251 2262 (-86) 2262 1350 (-8245)) (f7 0 2266 3286 (-2134) 3286 2262 (-5108)) (f7 (-7590) 1242 2048 3072 2364 1340 0) (f7 0 0 1024 2048 1340 (-2884) 0) (f7 0 0 (-8576) 1024 2364 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 (-2364) (-1340) 0 0 0) (f7 0 (-316) (-1340) (-2048) (-1024) (-218) 0) (f7 0 (-1340) (-5237) (-8821) (-5237) (-1242) (-218)) (f7 0 (-2262) (-8821) (-2262) (-8821) (-2266) (-1242)) (f7 (-326) (-1350) (-5237) (-1238) (-5237) (-1251) 0) (f7 0 0 (-1567) (-2262) (-1251) (-867) 0) (f7 0 0 (-543) (-1238) (-227) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 (-7131) (-4516) (-7130) 0 0) (f7 0 (-2736) 720 1872 1036 (-2864) 0) (f7 0 720 1872 (-1641) 1971 819 (-7496)) (f7 0 1152 (-1641) 3949 (-1641) 1961 (-4615)) (f7 (-6841) 711 1645 2797 1961 809 0) (f7 0 0 493 1053 809 (-343) 0) (f7 0 0 (-659) (-99) (-9071) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 343 99 659 0 0) (f7 0 343 (-809) (-1645) (-493) 441 0) (f7 0 (-809) (-5474) (-9314) (-1645) (-711) 441) (f7 0 (-1987) (-9314) (-13154) (-9314) (-2000) 0) (f7 333 (-819) (-5474) (-9314) (-5474) (-720) 0) (f7 0 0 (-1036) (-2012) (-720) 432 0) (f7 0 0 116 (-720) 432 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 (-3703) (-1600) 1263 0 0) (f7 0 180 1588 1635 2671 (-461) 0) (f7 0 1588 2996 (-2822) (-6) 1686 278) (f7 0 1434 0 0 0 3084 0) (f7 170 1578 (-6) 1676 3084 1676 0) (f7 0 0 1805 1408 1676 (-244) 0) (f7 0 0 397 0 (-5644) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 (-268) 0 (-397) 0 0) (f7 0 (-268) (-1676) (-1408) (-1805) (-397) 0) (f7 0 (-1676) (-9157) (-1676) (-9157) (-1578) (-170)) (f7 0 (-3084) (-1676) (-17861) (-13509) (-4660) (-26)) (f7 (-278) (-2966) (-9157) (-13509) (-2996) (-1588) 0) (f7 0 0 (-2671) (-1635) (-1588) (-180) 0) (f7 0 0 (-1263) (-227) (-180) 0 0)
private def a0 : Fin 7 → ℤ := f7 168 128 150 792 1624 2608 3952
private def a1 : Fin 7 → ℤ := f7 (-844) (-932) (-972) (-1036) (-1100) (-1268) (-1332)
private def a2 : Fin 7 → ℤ := f7 (-1277) (-1341) (-1509) (-1573) (-1637) (-1701) (-1765)
private def a3 : Fin 7 → ℤ := f7 3081 3017 2953 2889 2825 0 2697
private def a4 : Fin 7 → ℤ := f7 (-543) 0 (-861) (-232) (-296) (-360) (-424)
private def a5 : Fin 7 → ℤ := f7 424 360 296 232 168 0 (-64)
private def a6 : Fin 7 → ℤ := f7 64 (-104) (-168) (-232) (-296) (-360) (-528)
private def b0 : Fin 7 → ℤ := f7 17101 15976 15080 14467 14083 13955 14083
private def b1 : Fin 7 → ℤ := f7 (-27) 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 (-54) 0 0 0 (-597) 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 7663 7709 7535 7581 7627 8021 8067
private def a8 : Fin 7 → ℤ := f7 146 192 18 64 110 504 550
private def a9 : Fin 7 → ℤ := f7 (-109) (-173) (-128) (-64) 0 (-64) (-128)
private def a10 : Fin 7 → ℤ := f7 64 0 (-64) (-128) (-3974) (-256) (-320)
private def a11 : Fin 7 → ℤ := f7 (-14117) (-13925) (-13989) (-14053) (-13989) (-13925) (-13861)
private def a12 : Fin 7 → ℤ := f7 13688 13624 13669 13733 13797 13733 13669
private def a13 : Fin 7 → ℤ := f7 0 (-64) (-534) (-64) 0 45 (-147)
private def b7 : Fin 7 → ℤ := f7 234 234 234 234 234 454 454
private def b8 : Fin 7 → ℤ := f7 (-220) (-220) (-220) (-220) (-220) 0 0
private def b9 : Fin 7 → ℤ := f7 (-9429) 0 96 206 96 (-14) (-564)
private def b10 : Fin 7 → ℤ := f7 294 367 257 367 440 330 220
private def b11 : Fin 7 → ℤ := f7 (-1431) (-1358) (-1248) (-1358) (-1468) (-1578) (-1688)
private def b12 : Fin 7 → ℤ := f7 440 330 220 294 0 257 367
private def b13 : Fin 7 → ℤ := f7 110 0 73 183 73 147 37
private def a14 : Fin 7 → ℤ := f7 19956 20077 21352 21473 21864 21565 23261
private def a15 : Fin 7 → ℤ := f7 (-9359) (-3184) (-1908) (-1788) (-1396) (-1695) 0
private def a16 : Fin 7 → ℤ := f7 (-689) 7 135 (-274) 126 254 (-3402)
private def b14 : Fin 7 → ℤ := f7 (-286) (-195) 0 121 316 436 632
private def b15 : Fin 7 → ℤ := f7 (-790) (-699) (-504) (-383) (-188) (-67) 128
private def b16 : Fin 7 → ℤ := f7 (-256) (-128) 0 128 316 444 662
private def a17 : Fin 7 → ℤ := f7 (-20515) (-20515) (-20515) (-20515) (-20515) (-20515) (-25172)
private def a18 : Fin 7 → ℤ := f7 20515 15943 20515 20515 5951 20515 20515
private def a19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b17 : Fin 7 → ℤ := f7 21784 21784 21748 21784 21784 21748 21784
private def b18 : Fin 7 → ℤ := f7 0 0 0 0 (-67) 0 (-7962)
private def b19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a21 : Fin 7 → ℤ := f7 0 (-109) (-218) (-202) (-227) (-336) (-320)
private def a22 : Fin 7 → ℤ := f7 (-3757) 119 10 (-16) 0 (-109) (-218)
private def a23 : Fin 7 → ℤ := f7 227 119 10 26 0 (-109) (-93)
private def a24 : Fin 7 → ℤ := f7 0 109 0 (-26) (-10) (-119) (-445)
private def b21 : Fin 7 → ℤ := f7 (-280) (-140) 0 (-73) 67 207 134
private def b22 : Fin 7 → ℤ := f7 (-5425) 207 134 274 414 341 (-3566)
private def b23 : Fin 7 → ℤ := f7 (-627) (-487) (-347) (-420) (-280) (-353) (-213)
private def b24 : Fin 7 → ℤ := f7 (-67) 73 0 140 280 207 (-213)
private def a25 : Fin 7 → ℤ := f7 50 (-206) (-29) (-355) (-177) 0 177
private def a26 : Fin 7 → ℤ := f7 227 405 79 256 0 177 285
private def a27 : Fin 7 → ℤ := f7 (-18898) (-18721) (-19047) (-18869) (-19125) (-18948) (-18841)
private def a28 : Fin 7 → ℤ := f7 18515 18259 18366 18543 18287 18394 18138
private def b25 : Fin 7 → ℤ := f7 38136 37924 38070 37302 37046 36278 35510
private def b26 : Fin 7 → ℤ := f7 (-179) (-213) (-246) (-279) (-492) (-346) (-1114)
private def b27 : Fin 7 → ℤ := f7 312 279 246 213 0 146 (-622)
private def b28 : Fin 7 → ℤ := f7 1224 456 200 346 133 100 67
private def a29 : Fin 7 → ℤ := f7 (-264) (-159) (-341) (-500) (-492) (-387) (-546)
private def a30 : Fin 7 → ℤ := f7 282 387 206 46 55 159 0
private def a31 : Fin 7 → ℤ := f7 378 387 (-381) 46 151 159 0
private def b29 : Fin 7 → ℤ := f7 139 424 0 285 41 740 496
private def b30 : Fin 7 → ℤ := f7 (-1402) (-701) (-1125) (-840) (-1084) (-385) (-703)
private def b31 : Fin 7 → ℤ := f7 840 596 421 457 0 912 1197
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a16 (xIdx s) + b16 (yIdx s)
  | 4 => a26 (xIdx s) + b26 (yIdx s)
  | 5 => a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a17 (xIdx s) + a22 (xIdx s) + b17 (yIdx s) + b22 (yIdx s)
  | 8 => m2 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 10 => m4 s
  | 12 => a29 (xIdx s) + b29 (yIdx s)
  | 13 => m6 s + a18 (xIdx s) + a21 (xIdx s) + b18 (yIdx s) + b21 (yIdx s)
  | 14 => m7 s + a3 (xIdx s) + a11 (xIdx s) + a25 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b25 (yIdx s)
  | 15 => m0 s + m8 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m10 s
  | 18 => m12 s
  | 22 => m14 s
  | 24 => a27 (xIdx s) + b27 (yIdx s)
  | 25 => a30 (xIdx s) + b30 (yIdx s)
  | 26 => m3 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m1 s + m9 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => m5 s + a5 (xIdx s) + a12 (xIdx s) + b5 (yIdx s) + b12 (yIdx s)
  | 33 => m11 s
  | 34 => a19 (xIdx s) + a23 (xIdx s) + a28 (xIdx s) + b19 (yIdx s) + b23 (yIdx s) + b28 (yIdx s)
  | 37 => m13 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a31 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b31 (yIdx s)
  | 45 => m15 s
  | 48 => a20 (xIdx s) + a24 (xIdx s) + b20 (yIdx s) + b24 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 7 && i.val != 9 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 21 && s.val != 36 && s.val != 35 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 34 && s.val != 48 && s.val != 41 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 14 && s.val != 7 && s.val != 0
private def okP (_ _ : Fin 49) : Bool := true
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 64 * ((-6 + X s0 + X s1) ^ 2 + (-10 + Y s0 + Y s1) ^ 2) ≤ 38643 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 68 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 2207 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 160 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -590 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 96 * ((10 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m7 s0 - 128 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 126 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -4027 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun s => 32 * s ^ 2), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun s => 16 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-4), fun _ => 0), (26, a8, 0, fun s => 27 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 16 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 8029 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 1 * s ^ 2), (3, a16, 6, fun s => 32 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 21384 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a17, 4, fun _ => 0), (13, a18, 0, fun _ => 0), (34, a19, 0, fun _ => 0), (48, a20, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a21, 10, fun _ => 0), (6, a22, (-6), fun _ => 0), (34, a23, 0, fun _ => 0), (48, a24, 0, fun s => 27 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 1 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a25, (-8), fun _ => 0), (4, a26, 4, fun _ => 0), (24, a27, 0, fun _ => 0), (34, a28, 0, fun s => 64 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a29, 0, fun _ => 0), (25, a30, 0, fun _ => 0), (38, a31, 0, fun s => 192 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 47 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun s => 32 * s ^ 2), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 13955 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-4), fun _ => 0), (26, b8, 0, fun s => 27 * s ^ 2), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 27 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 7 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 1 * s ^ 2), (3, b16, 0, fun s => 32 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 468 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b17, 4, fun _ => 0), (13, b18, 0, fun _ => 0), (34, b19, 0, fun _ => 0), (48, b20, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 21784 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b21, 0, fun _ => 0), (6, b22, 4, fun _ => 0), (34, b23, 0, fun _ => 0), (48, b24, 0, fun s => 35 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 67 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b25, 0, fun _ => 0), (4, b26, (-4), fun _ => 0), (24, b27, 0, fun _ => 0), (34, b28, 0, fun s => 64 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 38071 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b29, 0, fun _ => 0), (25, b30, 0, fun _ => 0), (38, b31, 0, fun s => 192 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 496 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 2443744 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1077637 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq7 : q 7 = 21) (hq9 : q 9 = 36) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 34) (hq23 : q 23 = 48) (hq27 : q 27 = 41) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 14) (hq44 : q 44 = 7) (hq47 : q 47 = 0) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := fun _ => rfl
  have hlink : ∀ i : Fin 49, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk7 : i = 7
    · subst hk7; rw [hq7]; decide +kernel
    by_cases hk9 : i = 9
    · subst hk9; rw [hq9]; decide +kernel
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
    by_cases hk20 : i = 20
    · subst hk20; rw [hq20]; decide +kernel
    by_cases hk21 : i = 21
    · subst hk21; rw [hq21]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk27 : i = 27
    · subst hk27; rw [hq27]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk43 : i = 43
    · subst hk43; rw [hq43]; decide +kernel
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk7 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3521381 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_8 : (m0 (q 15) + m1 (q 31)) - 64 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 38643 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-10 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_21, Xf_48, Xf_1, Xf_0, Yf_21, Yf_48, Yf_1, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 68 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 2207 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : (m4 (q 10) + m5 (q 32)) - 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -590 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (0 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_34, Xf_14, Yf_34, Yf_14]; try ring
    rw [heq]; linarith
  have h2d_14 : m6 (q 13) - 96 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_41, Xf_42, Yf_41, Yf_42]; linarith
  have h2d_15 : m7 (q 14) - 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m8 (q 15) + m9 (q 31)) - 126 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -4027 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m10 (q 16) + m11 (q 33)) - 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m12 (q 18) + m13 (q 37)) - 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m14 (q 22) + m15 (q 45)) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (32 * Sx q 6 ^ 2 + 16 * Sx q 3 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (27 * Sx q 9 ^ 2 + 16 * Sx q 3 ^ 2) ≤ 8029 := by
    convert chainVal_zero_le_dpList xq sx1 8029 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 3)) - (1 * Sx q 16 ^ 2 + 32 * Sx q 4 ^ 2) ≤ 21384 := by
    convert chainVal_zero_le_dpList xq sx2 21384 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_21, Xf_35, Xf_47, Xf_48, Xf_41, Xf_6, Xf_1, Xf_14, Xf_0]; ring
  have hcx_3 : (a17 (xq 6) + a18 (xq 13) + a19 (xq 34) + a20 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a21 (xq 13) + a22 (xq 6) + a23 (xq 34) + a24 (xq 48)) - (27 * Sx q 7 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx4 1 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_5, Xf_41, Xf_42]; ring
  have hcx_5 : (a25 (xq 14) + a26 (xq 4) + a27 (xq 24) + a28 (xq 34)) - (64 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq19, hq29, hq39, hq44, Xf_36, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a29 (xq 12) + a30 (xq 25) + a31 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ 47 := by
    convert chainVal_zero_le_dpList xq sx6 47 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (32 * Sy q 6 ^ 2) ≤ 13955 := by
    convert chainVal_zero_le_dpList yq sy0 13955 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (27 * Sy q 9 ^ 2 + 27 * Sy q 3 ^ 2) ≤ 7 := by
    convert chainVal_zero_le_dpList yq sy1 7 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 3)) - (1 * Sy q 16 ^ 2 + 32 * Sy q 4 ^ 2) ≤ 468 := by
    convert chainVal_zero_le_dpList yq sy2 468 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_21, Yf_35, Yf_47, Yf_48, Yf_41, Yf_6, Yf_1, Yf_14, Yf_0]; ring
  have hcy_3 : (b17 (yq 6) + b18 (yq 13) + b19 (yq 34) + b20 (yq 48)) - (0) ≤ 21784 := by
    convert chainVal_zero_le_dpList yq sy3 21784 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b21 (yq 13) + b22 (yq 6) + b23 (yq 34) + b24 (yq 48)) - (35 * Sy q 7 ^ 2) ≤ 67 := by
    convert chainVal_zero_le_dpList yq sy4 67 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_5, Yf_41, Yf_42]; ring
  have hcy_5 : (b25 (yq 14) + b26 (yq 4) + b27 (yq 24) + b28 (yq 34)) - (64 * Sy q 5 ^ 2) ≤ 38071 := by
    convert chainVal_zero_le_dpList yq sy5 38071 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq19, hq29, hq39, hq44, Yf_36, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b29 (yq 12) + b30 (yq 25) + b31 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ 496 := by
    convert chainVal_zero_le_dpList yq sy6 496 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_36, Xf_47, Xf_13, Xf_1, Yf_36, Yf_47, Yf_13, Yf_1]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_21 : 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) = 48 := by
    rw [Sx_21, Sy_21, hq20, hq41, Xf_5, Xf_42, Yf_5, Yf_42]; decide +kernel
  have hz_22 : 10 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) = 0 := by
    rw [Sx_22, Sy_22, hq21, hq43, Xf_34, Xf_14, Yf_34, Yf_14]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 15) + m1 (q 31)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 10) + m5 (q 32)) + (m6 (q 13)) + (m7 (q 14)) + (m8 (q 15) + m9 (q 31)) + (m10 (q 16) + m11 (q 33)) + (m12 (q 18) + m13 (q 37)) + (m14 (q 22) + m15 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 3)) + (a17 (xq 6) + a18 (xq 13) + a19 (xq 34) + a20 (xq 48)) + (a21 (xq 13) + a22 (xq 6) + a23 (xq 34) + a24 (xq 48)) + (a25 (xq 14) + a26 (xq 4) + a27 (xq 24) + a28 (xq 34)) + (a29 (xq 12) + a30 (xq 25) + a31 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 3)) + (b17 (yq 6) + b18 (yq 13) + b19 (yq 34) + b20 (yq 48)) + (b21 (yq 13) + b22 (yq 6) + b23 (yq 34) + b24 (yq 48)) + (b25 (yq 14) + b26 (yq 4) + b27 (yq 24) + b28 (yq 34)) + (b29 (yq 12) + b30 (yq 25) + b31 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a16 (xq 3) + b16 (yq 3)) + (a26 (xq 4) + b26 (yq 4)) + (a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a17 (xq 6) + a22 (xq 6) + b17 (yq 6) + b22 (yq 6)) + 0 + (m2 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + 0 + (m4 (q 10)) + 0 + (a29 (xq 12) + b29 (yq 12)) + (m6 (q 13) + a18 (xq 13) + a21 (xq 13) + b18 (yq 13) + b21 (yq 13)) + (m7 (q 14) + a3 (xq 14) + a11 (xq 14) + a25 (xq 14) + b3 (yq 14) + b11 (yq 14) + b25 (yq 14)) + (m0 (q 15) + m8 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m10 (q 16)) + 0 + (m12 (q 18)) + 0 + 0 + 0 + (m14 (q 22)) + 0 + (a27 (xq 24) + b27 (yq 24)) + (a30 (xq 25) + b30 (yq 25)) + (m3 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m1 (q 31) + m9 (q 31) + a15 (xq 31) + b15 (yq 31)) + (m5 (q 32) + a5 (xq 32) + a12 (xq 32) + b5 (yq 32) + b12 (yq 32)) + (m11 (q 33)) + (a19 (xq 34) + a23 (xq 34) + a28 (xq 34) + b19 (yq 34) + b23 (yq 34) + b28 (yq 34)) + 0 + 0 + (m13 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a31 (xq 38) + b6 (yq 38) + b13 (yq 38) + b31 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m15 (q 45)) + 0 + 0 + (a20 (xq 48) + a24 (xq 48) + b20 (yq 48) + b24 (yq 48)) = _; abel
  have hbud : (64 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 68 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 96 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 126 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 32 * Sx q 6 ^ 2 + 16 * Sx q 3 ^ 2 + 27 * Sx q 9 ^ 2 + 16 * Sx q 3 ^ 2 + 1 * Sx q 16 ^ 2 + 32 * Sx q 4 ^ 2 + 27 * Sx q 7 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 32 * Sy q 6 ^ 2 + 27 * Sy q 9 ^ 2 + 27 * Sy q 3 ^ 2 + 1 * Sy q 16 ^ 2 + 32 * Sy q 4 ^ 2 + 35 * Sy q 7 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 1664 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_10, hz_12, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_8, h2d_9, h2d_11, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L1

namespace L2
private def U : Fin 49 → ℤ := f49 (f7 (-7944) (-7176) (-10090) (-8650) 0 1 1) (f7 0 1 16000 (-6278) 33488 0 1) (f7 0 746 (-6342) 33904 (-6714) 34320 30576) (f7 21280 (-6430) 57888 (-13290) (-4662) (-15790) 32656) (f7 (-7944) 40976 (-7944) 1 1 (-5882) 1) (f7 58464 (-7944) (-4870) 1 39312 (-7944) 59040) (f7 (-7944) 25120 35568 (-3554) (-7944) 64800 (-6322))
private def V : Fin 49 → ℤ := f49 (f7 0 0 22226 20236 22264 0 0) (f7 0 18503 13515 12101 13528 18530 0) (f7 0 13559 9512 8728 9512 13524 22312) (f7 20290 12109 8728 7944 8728 12175 20455) (f7 22269 13581 9512 8728 9512 13546 0) (f7 0 0 13577 12197 13590 18626 0) (f7 0 0 22660 20601 22757 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 3634 3593 3559 0 0) (f7 0 3552 3428 3386 3428 3477 0) (f7 0 3428 2022 3262 2201 3356 3477) (f7 3593 2921 991 0 3262 2890 3518) (f7 3469 3345 3304 3262 3304 3428 0) (f7 0 0 3262 3304 3428 3559 0) (f7 0 0 3304 3345 3144 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 290 248 290 0 0) (f7 0 207 83 41 83 132 0) (f7 0 83 (-1374) (-83) (-41) 83 132) (f7 248 (-424) (-83) (-3345) (-83) (-455) 173) (f7 124 0 (-41) (-2274) (-41) 83 0) (f7 0 0 (-83) (-41) 83 214 0) (f7 0 0 (-41) 0 41 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 (-276) (-177) (-58) 0 0) (f7 0 (-276) (-116) (-17) 102 34 0) (f7 0 (-160) 0 (-160) 0 (-126) (-286)) (f7 (-295) (-135) (-160) 0 (-160) (-201) (-1361)) (f7 (-1750) (-182) 0 (-160) (-385) (-52) 0) (f7 0 0 (-162) (-222) (-192) (-212) 0) (f7 0 0 (-322) (-382) (-352) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 352 382 322 0 0) (f7 0 212 192 222 160 320 0) (f7 0 52 (-2410) 160 0 160 342) (f7 361 (-1107) 160 320 160 135 295) (f7 286 126 (-2410) 160 0 160 0) (f7 0 0 (-102) 17 (-556) 276 0) (f7 0 0 58 177 276 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 480 384 480 0 0) (f7 0 1248 960 864 960 1248 0) (f7 0 1920 1632 1536 1632 1920 2400) (f7 3264 2784 2496 2400 2496 2784 3264) (f7 4320 3840 3552 3456 3552 3840 0) (f7 0 0 4800 4704 4800 5088 0) (f7 0 0 6240 6144 6240 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 6400 6272 6400 0 0) (f7 0 5120 4736 4608 4736 5120 0) (f7 0 3712 3328 3200 3328 3712 4352) (f7 3200 2560 2176 2048 2176 2560 3200) (f7 2304 1664 1280 1152 1280 1664 0) (f7 0 0 640 512 640 1024 0) (f7 0 0 256 128 256 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 275 52 334 0 0) (f7 0 1194 592 162 (-2062) (-182) 0) (f7 0 (-2536) (-5791) (-96) (-5695) (-2825) (-354)) (f7 469 (-3029) 241 (-8379) (-441) (-3419) (-441)) (f7 1187 (-1803) (-5036) (-103) (-4940) (-2092) 0) (f7 0 0 (-2111) (-17) (-103) (-182) 0) (f7 0 0 155 0 155 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 630 946 688 0 0) (f7 0 1549 946 (-2521) 258 172 0) (f7 0 1284 (-5436) (-6797) (-5340) (-2471) 0) (f7 1628 (-2674) (-6595) (-7956) (-86) (-172) (-86)) (f7 1542 940 (-4682) (-6042) (-4585) (-86) 0) (f7 0 0 (-1757) 0 (-1674) 172 0) (f7 0 0 509 423 509 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 (-948) (-768) (-512) 0 0) (f7 0 (-948) (-692) (-512) (-706) (-450) 0) (f7 0 (-736) (-480) (-256) (-450) (-702) (-3009)) (f7 (-548) (-502) (-256) 0 (-256) (-512) (-768)) (f7 (-2966) (-758) (-512) (-256) (-512) (-724) 0) (f7 0 0 (-754) (-670) (-768) (-1916) 0) (f7 0 0 (-3358) (-2595) (-3454) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 1024 926 1010 0 0) (f7 0 980 768 512 754 1010 0) (f7 0 724 512 (-1165) 512 758 371) (f7 768 512 (-1165) (-2061) (-1165) 502 548) (f7 958 702 450 256 480 736 0) (f7 0 0 706 512 692 948 0) (f7 0 0 512 768 948 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 274 0 0) (f7 0 (-288) 0 274 (-14) 274 0) (f7 0 (-44) 244 0 274 (-10) (-1997)) (f7 (-111) 177 (-653) (-1229) 0 (-21) (-309)) (f7 (-1954) (-66) 222 0 212 (-32) 0) (f7 0 0 (-62) (-42) (-76) (-320) 0) (f7 0 0 (-46) (-1647) (-2442) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 364 330 46 0 0) (f7 0 320 76 42 62 292 0) (f7 0 32 (-1154) (-2114) (-1154) 66 354) (f7 309 21 (-2114) 288 44 (-177) 111) (f7 298 10 (-1154) (-2114) (-244) 44 0) (f7 0 0 14 (-274) 0 288 0) (f7 0 0 (-274) 0 0 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 96 (-414) (-954) 0 0) (f7 0 96 448 551 346 698 0) (f7 0 448 (-105) (-809) (-105) 346 (-1001)) (f7 (-78) 274 (-809) (-1513) 1028 207 (-145)) (f7 (-958) 324 676 (-809) (-105) 324 0) (f7 0 0 342 186 281 (-291) 0) (f7 0 0 (-10) (-166) (-1446) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 71 166 10 0 0) (f7 0 28 (-281) (-186) (-614) 0 0) (f7 0 (-324) (-676) (-324) (-2214) (-324) (-37)) (f7 145 (-1067) (-3302) (-676) (-3302) (-274) 78) (f7 6 (-346) (-676) (-324) (-96) (-632) 0) (f7 0 0 (-346) (-1154) (-676) (-96) 0) (f7 0 0 6 (-199) (-96) 0 0)
private def a0 : Fin 7 → ℤ := f7 0 14 96 (-10) 444 690 1014
private def a1 : Fin 7 → ℤ := f7 5 0 5 0 5 (-10) (-15)
private def a2 : Fin 7 → ℤ := f7 5 10 (-5) (-10) (-5) (-10) (-5)
private def a3 : Fin 7 → ℤ := f7 0 (-5) 0 (-5) 0 (-1045) 0
private def a4 : Fin 7 → ℤ := f7 15 19 5 0 (-70) 0 5
private def a5 : Fin 7 → ℤ := f7 (-19) (-24) (-19) (-24) (-19) (-34) (-39)
private def a6 : Fin 7 → ℤ := f7 19 (-27) 0 5 0 5 (-10)
private def b0 : Fin 7 → ℤ := f7 716 (-142) 175 0 (-110) (-163) (-138)
private def b1 : Fin 7 → ℤ := f7 (-64) (-79) (-93) (-107) (-122) (-136) (-1949)
private def b2 : Fin 7 → ℤ := f7 (-7891) (-7906) (-7920) (-7934) (-8099) (-7963) (-7977)
private def b3 : Fin 7 → ℤ := f7 29 14 0 (-14) (-29) (-43) (-57)
private def b4 : Fin 7 → ℤ := f7 11299 11285 11270 11256 11242 11227 11213
private def b5 : Fin 7 → ℤ := f7 (-3164) (-3178) (-3193) (-3207) (-3221) (-3236) (-3250)
private def b6 : Fin 7 → ℤ := f7 57 14 0 14 0 (-14) (-29)
private def a7 : Fin 7 → ℤ := f7 280 143 (-44) 0 (-7) (-16) (-23)
private def a8 : Fin 7 → ℤ := f7 198 61 (-75) (-82) (-91) (-98) (-105)
private def a9 : Fin 7 → ℤ := f7 3312 3285 3280 3248 3280 3199 3172
private def a10 : Fin 7 → ℤ := f7 (-2795) (-2876) (-2903) (-2876) (-2935) (-2908) (-2935)
private def a11 : Fin 7 → ℤ := f7 (-318) (-345) (-372) (-399) (-404) (-431) (-404)
private def a12 : Fin 7 → ℤ := f7 32 5 0 (-27) 0 (-81) (-109)
private def a13 : Fin 7 → ℤ := f7 0 (-81) (-109) (-81) (-109) (-113) (-141)
private def b7 : Fin 7 → ℤ := f7 2 (-11) (-13) 0 (-13) 11 (-2)
private def b8 : Fin 7 → ℤ := f7 20 7 4 18 (-146) 29 15
private def b9 : Fin 7 → ℤ := f7 (-1719) (-4) (-22) (-4) 7 (-11) 0
private def b10 : Fin 7 → ℤ := f7 (-22) (-11) (-247) (-18) 0 (-18) (-7)
private def b11 : Fin 7 → ℤ := f7 (-42) (-31) (-13) (-31) (-20) (-37) (-26)
private def b12 : Fin 7 → ℤ := f7 (-11) (-29) (-18) 0 (-18) (-7) (-24)
private def b13 : Fin 7 → ℤ := f7 13 (-4) 7 (-11) 0 18 0
private def a14 : Fin 7 → ℤ := f7 157 (-311) 377 0 (-377) (-407) (-157)
private def a15 : Fin 7 → ℤ := f7 326 (-142) 546 169 (-209) (-238) 12
private def a16 : Fin 7 → ℤ := f7 (-2588) (-2887) (-3222) (-3426) (-3458) (-3298) (-2953)
private def a17 : Fin 7 → ℤ := f7 2447 2735 2723 2708 2740 2673 2321
private def b14 : Fin 7 → ℤ := f7 (-624) (-546) (-204) (-310) (-300) (-222) 120
private def b15 : Fin 7 → ℤ := f7 (-402) (-324) 18 (-157) (-78) 0 342
private def b16 : Fin 7 → ℤ := f7 (-116) (-128) (-192) (-224) (-128) 160 627
private def b17 : Fin 7 → ℤ := f7 (-380) 128 160 192 160 192 96
private def a18 : Fin 7 → ℤ := f7 (-794) 62 46 31 15 0 (-15)
private def a19 : Fin 7 → ℤ := f7 0 (-15) (-31) (-46) (-62) (-77) (-93)
private def a20 : Fin 7 → ℤ := f7 15 0 (-15) (-31) (-46) (-62) (-77)
private def a21 : Fin 7 → ℤ := f7 31 46 22 15 0 (-15) (-31)
private def b18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-1058)
private def b19 : Fin 7 → ℤ := f7 2048 2048 2048 2048 2048 2048 2048
private def b20 : Fin 7 → ℤ := f7 (-2048) (-2048) (-2048) (-2048) (-2048) (-2048) (-2048)
private def b21 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a22 : Fin 7 → ℤ := f7 (-3513) (-3513) (-3513) (-3513) (-3513) (-3513) (-3513)
private def a23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a24 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a25 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b22 : Fin 7 → ℤ := f7 (-19) (-1247) 38 (-4) 0 44 11
private def b23 : Fin 7 → ℤ := f7 (-6344) (-6316) (-6297) (-6339) (-6310) (-6282) (-6324)
private def b24 : Fin 7 → ℤ := f7 (-54) (-95) (-76) (-57) (-81) (-61) (-42)
private def b25 : Fin 7 → ℤ := f7 (-187) 22 42 0 28 57 (-69)
private def a26 : Fin 7 → ℤ := f7 66 75 44 33 22 (-9) 0
private def a27 : Fin 7 → ℤ := f7 (-61) (-53) (-83) (-94) (-105) (-136) (-127)
private def a28 : Fin 7 → ℤ := f7 44 53 22 11 0 (-31) (-22)
private def a29 : Fin 7 → ℤ := f7 105 41 83 19 42 11 0
private def b26 : Fin 7 → ℤ := f7 94 78 61 24 0 (-37) (-54)
private def b27 : Fin 7 → ℤ := f7 (-6538) (-6575) (-6641) (-6608) (-6625) (-6641) (-6678)
private def b28 : Fin 7 → ℤ := f7 5230 6610 6594 6577 6531 6544 6507
private def b29 : Fin 7 → ℤ := f7 158 134 97 81 64 (-206) 31
private def a30 : Fin 7 → ℤ := f7 3509 3459 3410 3411 3362 3363 3314
private def a31 : Fin 7 → ℤ := f7 195 146 96 98 48 50 0
private def a32 : Fin 7 → ℤ := f7 (-3411) (-3461) (-3459) (-3509) (-3558) (-3557) (-3606)
private def b30 : Fin 7 → ℤ := f7 (-11461) (-10080) (-10115) (-10120) (-10153) (-10108) (-10142)
private def b31 : Fin 7 → ℤ := f7 (-29) (-34) (-68) (-73) (-107) (-61) (-95)
private def b32 : Fin 7 → ℤ := f7 73 39 34 0 (-153) 12 7
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a17 (xIdx s) + b17 (yIdx s)
  | 4 => a27 (xIdx s) + b27 (yIdx s)
  | 5 => a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a18 (xIdx s) + a23 (xIdx s) + b18 (yIdx s) + b23 (yIdx s)
  | 7 => a16 (xIdx s) + b16 (yIdx s)
  | 8 => m0 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 10 => m2 s
  | 12 => a30 (xIdx s) + b30 (yIdx s)
  | 13 => m4 s + a19 (xIdx s) + a22 (xIdx s) + b19 (yIdx s) + b22 (yIdx s)
  | 14 => m5 s + a3 (xIdx s) + a11 (xIdx s) + a26 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b26 (yIdx s)
  | 15 => m6 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m8 s
  | 18 => m10 s
  | 22 => m12 s
  | 24 => a28 (xIdx s) + b28 (yIdx s)
  | 25 => a31 (xIdx s) + b31 (yIdx s)
  | 26 => m1 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m7 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => m3 s + a5 (xIdx s) + a12 (xIdx s) + b5 (yIdx s) + b12 (yIdx s)
  | 33 => m9 s
  | 34 => a20 (xIdx s) + a24 (xIdx s) + a29 (xIdx s) + b20 (yIdx s) + b24 (yIdx s) + b29 (yIdx s)
  | 37 => m11 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a32 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b32 (yIdx s)
  | 45 => m13 s
  | 48 => a21 (xIdx s) + a25 (xIdx s) + b21 (yIdx s) + b25 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 9 && i.val != 11 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 36 && s.val != 35 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 34 && s.val != 48 && s.val != 41 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 14 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 7 && s.val == 21)) && (!(i.val == 7 && s.val == 28))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 10 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 3449 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 40 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_14_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 24 * ((10 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 32 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 21 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 24 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 72 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 88 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun s => 7 * s ^ 2), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun s => 1 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 36 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-4), fun _ => 0), (26, a8, 0, fun s => 13 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 6 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -29 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 10 * s ^ 2), (7, a16, 0, fun s => 16 * s ^ 2), (3, a17, 6, fun s => 8 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ -376 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a18, 4, fun _ => 0), (13, a19, 0, fun _ => 0), (34, a20, 0, fun _ => 0), (48, a21, 0, fun s => 3 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 5 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a22, 10, fun _ => 0), (6, a23, (-6), fun _ => 0), (34, a24, 0, fun _ => 0), (48, a25, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ -3513 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a26, (-8), fun _ => 0), (4, a27, 4, fun _ => 0), (24, a28, 0, fun _ => 0), (34, a29, 0, fun s => 16 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 1 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a30, 0, fun _ => 0), (25, a31, 0, fun _ => 0), (38, a32, 0, fun s => 48 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 1 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun s => 8 * s ^ 2), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun s => 3 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -159 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-4), fun _ => 0), (26, b8, 0, fun s => 1 * s ^ 2), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 4 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 15 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 10 * s ^ 2), (7, b16, 2, fun s => 16 * s ^ 2), (3, b17, 4, fun s => 8 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 18 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b18, 4, fun _ => 0), (13, b19, 0, fun _ => 0), (34, b20, 0, fun _ => 0), (48, b21, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b22, 0, fun _ => 0), (6, b23, 4, fun _ => 0), (34, b24, 0, fun _ => 0), (48, b25, 0, fun s => 10 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -6296 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b26, 0, fun _ => 0), (4, b27, (-4), fun _ => 0), (24, b28, 0, fun _ => 0), (34, b29, 0, fun s => 16 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 62 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b30, 0, fun _ => 0), (25, b31, 0, fun _ => 0), (38, b32, 0, fun s => 48 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ -10141 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 422488 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 509635 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq9 : q 9 = 36) (hq11 : q 11 = 35) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 34) (hq23 : q 23 = 48) (hq27 : q 27 = 41) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 14) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_7_21 : q 7 ≠ 21) (hne_7_28 : q 7 ≠ 28) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 7 && (q i).val == 21)) = true := by
      by_cases hi : i = 7
      · subst hi; have : ((q 7).val == 21) = false := beq_false_of_ne (fun e => hne_7_21 (Fin.ext e)); simp [this]
      · have : (i.val == 7) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 7 && (q i).val == 28)) = true := by
      by_cases hi : i = 7
      · subst hi; have : ((q 7).val == 28) = false := beq_false_of_ne (fun e => hne_7_28 (Fin.ext e)); simp [this]
      · have : (i.val == 7) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, Bool.and_true]
  have hlink : ∀ i : Fin 49, 4 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk9 : i = 9
    · subst hk9; rw [hq9]; decide +kernel
    by_cases hk11 : i = 11
    · subst hk11; rw [hq11]; decide +kernel
    by_cases hk17 : i = 17
    · subst hk17; rw [hq17]; decide +kernel
    by_cases hk19 : i = 19
    · subst hk19; rw [hq19]; decide +kernel
    by_cases hk20 : i = 20
    · subst hk20; rw [hq20]; decide +kernel
    by_cases hk21 : i = 21
    · subst hk21; rw [hq21]; decide +kernel
    by_cases hk23 : i = 23
    · subst hk23; rw [hq23]; decide +kernel
    by_cases hk27 : i = 27
    · subst hk27; rw [hq27]; decide +kernel
    by_cases hk29 : i = 29
    · subst hk29; rw [hq29]; decide +kernel
    by_cases hk35 : i = 35
    · subst hk35; rw [hq35]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk43 : i = 43
    · subst hk43; rw [hq43]; decide +kernel
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 49, W i * R (q i)) ≤ 932123 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 4 * W i * R (q i)) = 4 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 10 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 3449 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : (m2 (q 10) + m3 (q 32)) - 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 0 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (0 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_34, Xf_14, Yf_34, Yf_14]; try ring
    rw [heq]; linarith
  have h2d_14 : m4 (q 13) - 24 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) ≤ 0 := by
    have hb := b2_14_ok (q 13) (hokS 13 (by decide))
    rw [Sx_14, Sy_14, hq27, hq41, Xf_41, Xf_42, Yf_41, Yf_42]; linarith
  have h2d_15 : m5 (q 14) - 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 21 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 24 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m8 (q 16) + m9 (q 33)) - 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m10 (q 18) + m11 (q 37)) - 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m12 (q 22) + m13 (q 45)) - 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (7 * Sx q 6 ^ 2 + 1 * Sx q 3 ^ 2) ≤ 36 := by
    convert chainVal_zero_le_dpList xq sx0 36 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (13 * Sx q 9 ^ 2 + 6 * Sx q 3 ^ 2) ≤ -29 := by
    convert chainVal_zero_le_dpList xq sx1 (-29) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) - (10 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 8 * Sx q 4 ^ 2) ≤ -376 := by
    convert chainVal_zero_le_dpList xq sx2 (-376) dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_41, Xf_6, Xf_1, Xf_14, Xf_0]; ring
  have hcx_3 : (a18 (xq 6) + a19 (xq 13) + a20 (xq 34) + a21 (xq 48)) - (3 * Sx q 7 ^ 2) ≤ 5 := by
    convert chainVal_zero_le_dpList xq sx3 5 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq20, hq27, hq41, Xf_5, Xf_41, Xf_42]; ring
  have hcx_4 : (a22 (xq 13) + a23 (xq 6) + a24 (xq 34) + a25 (xq 48)) - (0) ≤ -3513 := by
    convert chainVal_zero_le_dpList xq sx4 (-3513) dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a26 (xq 14) + a27 (xq 4) + a28 (xq 24) + a29 (xq 34)) - (16 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx5 1 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq19, hq29, hq39, hq44, Xf_36, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a30 (xq 12) + a31 (xq 25) + a32 (xq 38)) - (48 * Sx q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx6 1 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (8 * Sy q 6 ^ 2 + 3 * Sy q 3 ^ 2) ≤ -159 := by
    convert chainVal_zero_le_dpList yq sy0 (-159) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (1 * Sy q 9 ^ 2 + 4 * Sy q 3 ^ 2) ≤ 15 := by
    convert chainVal_zero_le_dpList yq sy1 15 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) - (10 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 8 * Sy q 4 ^ 2) ≤ 18 := by
    convert chainVal_zero_le_dpList yq sy2 18 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_41, Yf_6, Yf_1, Yf_14, Yf_0]; ring
  have hcy_3 : (b18 (yq 6) + b19 (yq 13) + b20 (yq 34) + b21 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b22 (yq 13) + b23 (yq 6) + b24 (yq 34) + b25 (yq 48)) - (10 * Sy q 7 ^ 2) ≤ -6296 := by
    convert chainVal_zero_le_dpList yq sy4 (-6296) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq41, Yf_5, Yf_41, Yf_42]; ring
  have hcy_5 : (b26 (yq 14) + b27 (yq 4) + b28 (yq 24) + b29 (yq 34)) - (16 * Sy q 5 ^ 2) ≤ 62 := by
    convert chainVal_zero_le_dpList yq sy5 62 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq19, hq29, hq39, hq44, Yf_36, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b30 (yq 12) + b31 (yq 25) + b32 (yq 38)) - (48 * Sy q 13 ^ 2) ≤ -10141 := by
    convert chainVal_zero_le_dpList yq sy6 (-10141) dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_36, Xf_47, Xf_13, Xf_1, Yf_36, Yf_47, Yf_13, Yf_1]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_18 : 6 * (Sx q 18 ^ 2 + Sy q 18 ^ 2) = 24 := by
    rw [Sx_18, Sy_18, hq17, hq35, Xf_43, Xf_6, Yf_43, Yf_6]; decide +kernel
  have hz_20 : 8 * (Sx q 20 ^ 2 + Sy q 20 ^ 2) = 0 := by
    rw [Sx_20, Sy_20, hq19, hq39, Xf_47, Xf_1, Yf_47, Yf_1]; decide +kernel
  have hz_21 : 12 * (Sx q 21 ^ 2 + Sy q 21 ^ 2) = 48 := by
    rw [Sx_21, Sy_21, hq20, hq41, Xf_5, Xf_42, Yf_5, Yf_42]; decide +kernel
  have hz_22 : 10 * (Sx q 22 ^ 2 + Sy q 22 ^ 2) = 0 := by
    rw [Sx_22, Sy_22, hq21, hq43, Xf_34, Xf_14, Yf_34, Yf_14]; decide +kernel
  have hz_24 : 8 * (Sx q 24 ^ 2 + Sy q 24 ^ 2) = 0 := by
    rw [Sx_24, Sy_24, hq23, hq47, Xf_48, Xf_0, Yf_48, Yf_0]; decide +kernel
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 10) + m3 (q 32)) + (m4 (q 13)) + (m5 (q 14)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 16) + m9 (q 33)) + (m10 (q 18) + m11 (q 37)) + (m12 (q 22) + m13 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) + (a18 (xq 6) + a19 (xq 13) + a20 (xq 34) + a21 (xq 48)) + (a22 (xq 13) + a23 (xq 6) + a24 (xq 34) + a25 (xq 48)) + (a26 (xq 14) + a27 (xq 4) + a28 (xq 24) + a29 (xq 34)) + (a30 (xq 12) + a31 (xq 25) + a32 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) + (b18 (yq 6) + b19 (yq 13) + b20 (yq 34) + b21 (yq 48)) + (b22 (yq 13) + b23 (yq 6) + b24 (yq 34) + b25 (yq 48)) + (b26 (yq 14) + b27 (yq 4) + b28 (yq 24) + b29 (yq 34)) + (b30 (yq 12) + b31 (yq 25) + b32 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a27 (xq 4) + b27 (yq 4)) + (a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a18 (xq 6) + a23 (xq 6) + b18 (yq 6) + b23 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m0 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + 0 + (m2 (q 10)) + 0 + (a30 (xq 12) + b30 (yq 12)) + (m4 (q 13) + a19 (xq 13) + a22 (xq 13) + b19 (yq 13) + b22 (yq 13)) + (m5 (q 14) + a3 (xq 14) + a11 (xq 14) + a26 (xq 14) + b3 (yq 14) + b11 (yq 14) + b26 (yq 14)) + (m6 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m8 (q 16)) + 0 + (m10 (q 18)) + 0 + 0 + 0 + (m12 (q 22)) + 0 + (a28 (xq 24) + b28 (yq 24)) + (a31 (xq 25) + b31 (yq 25)) + (m1 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m7 (q 31) + a15 (xq 31) + b15 (yq 31)) + (m3 (q 32) + a5 (xq 32) + a12 (xq 32) + b5 (yq 32) + b12 (yq 32)) + (m9 (q 33)) + (a20 (xq 34) + a24 (xq 34) + a29 (xq 34) + b20 (yq 34) + b24 (yq 34) + b29 (yq 34)) + 0 + 0 + (m11 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a32 (xq 38) + b6 (yq 38) + b13 (yq 38) + b32 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m13 (q 45)) + 0 + 0 + (a21 (xq 48) + a25 (xq 48) + b21 (yq 48) + b25 (yq 48)) = _; abel
  have hbud : (10 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 24 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) + 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 21 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 7 * Sx q 6 ^ 2 + 1 * Sx q 3 ^ 2 + 13 * Sx q 9 ^ 2 + 6 * Sx q 3 ^ 2 + 10 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 8 * Sx q 4 ^ 2 + 3 * Sx q 7 ^ 2 + 16 * Sx q 5 ^ 2 + 48 * Sx q 13 ^ 2 + 8 * Sy q 6 ^ 2 + 3 * Sy q 3 ^ 2 + 1 * Sy q 9 ^ 2 + 4 * Sy q 3 ^ 2 + 10 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 8 * Sy q 4 ^ 2 + 10 * Sy q 7 ^ 2 + 16 * Sy q 5 ^ 2 + 48 * Sy q 13 ^ 2) + 416 ≤ 4 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_10, hz_12, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 6), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_11, h2d_14, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L2


private noncomputable def toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective (fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j h => hinj (by
      have hv : 7 * (g i).1.val + (g i).2.val = 7 * (g j).1.val + (g j).2.val := congrArg Fin.val h
      have h1 := (g i).2.isLt; have h2 := (g j).2.isLt
      ext <;> omega))

private theorem solve : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h43 h21 h27 h9
  let q := toPerm g hinj
  have hq : ∀ i, (q i).val = 7 * (g i).1.val + (g i).2.val := fun _ => rfl
  dsimp only; rw [obj_eq_grid g q hq]
  have hq47 : q 47 = 0 := Fin.ext (by simp [hq, h47])
  have hq23 : q 23 = 48 := Fin.ext (by simp [hq, h23])
  have hq35 : q 35 = 6 := Fin.ext (by simp [hq, h35])
  have hq41 : q 41 = 42 := Fin.ext (by simp [hq, h41])
  have hq11 : q 11 = 35 := Fin.ext (by simp [hq, h11])
  have hq17 : q 17 = 43 := Fin.ext (by simp [hq, h17])
  have hq44 : q 44 = 7 := Fin.ext (by simp [hq, h44])
  have hq19 : q 19 = 47 := Fin.ext (by simp [hq, h19])
  have hq29 : q 29 = 13 := Fin.ext (by simp [hq, h29])
  have hq39 : q 39 = 1 := Fin.ext (by simp [hq, h39])
  have hq20 : q 20 = 5 := Fin.ext (by simp [hq, h20])
  have hq43 : q 43 = 14 := Fin.ext (by simp [hq, h43])
  have hq21 : q 21 = 34 := Fin.ext (by simp [hq, h21])
  have hq27 : q 27 = 41 := Fin.ext (by simp [hq, h27])
  have hq9 : q 9 = 36 := Fin.ext (by simp [hq, h9])
  by_cases heq_7_28 : q 7 = 28
  · exact L0.bound q heq_7_28 hq9 hq11 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq35 hq39 hq41 hq43 hq44 hq47
  ·
    by_cases heq_7_21 : q 7 = 21
    · exact L1.bound q heq_7_21 hq9 hq11 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq35 hq39 hq41 hq43 hq44 hq47
    · exact L2.bound q hq9 hq11 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq35 hq39 hq41 hq43 hq44 hq47 heq_7_21 heq_7_28

end OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1

theorem omaChildProof0 : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1.solve

end

section
open scoped BigOperators
open Finset
/- Complete the second child of the forward-order first refinement in the winning seven-grid branch. Its fifteen fixed numbered tiles define the first seat menu. A board above the target must lie in the proved smaller menu, where an independent second integer price proves the bound. Each transition and the final bound are certified by integral assignment prices and the actual divisor moments, with no numerical optimizer used by Lean. The centered divisor identity and ancestral case splits are due to thehalvo, sbkoth and meishijin10086. -/

namespace G7R
def r0 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def r1 : Array ℤ := #[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000,807240,860160,914760,971040,1029000,1088640]
def r2 : Array ℤ := #[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840,612360,658560,706440,756000]
def r3 : Array ℤ := #[1224720,1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120,888720,967680,1050000,1135680,1224720]
def r4 : Array ℤ := #[1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080]
def r5 : Array ℤ := #[1088640,1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840]
def r6 : Array ℤ := #[971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000,370440,406560,444360,483840,525000,567840]
def r7 : Array ℤ := #[1029000,971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240]
def r8 : Array ℤ := #[971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240,336000]
def r9 : Array ℤ := #[1224720,1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880]
def r10 : Array ℤ := #[1135680,1050000,967680,888720,813120,740880,672000,606480,544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320,606480,672000,740880,813120]
def r11 : Array ℤ := #[706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000,215040,242760,272160,303240]
def r12 : Array ℤ := #[971040,914760,860160,807240,756000,706440,658560,612360,567840,525000,483840,444360,406560,370440,336000,303240,272160,242760,215040,189000,164640,141960,120960,101640,84000,68040,53760,41160,30240,21000,13440,7560,3360,840,0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640]
def r13 : Array ℤ := #[1111320,1008000,909720,816480,728280,645120,567000,493920,425880,362880,304920,252000,204120,161280,123480,90720,63000,40320,22680,10080,2520,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000,645120,728280,816480,909720,1008000,1111320]
def r14 : Array ℤ := #[0,0,0,58918,49337,0,0,0,69815,123077,144532,121828,68092,0,0,124715,201936,241416,201462,122991,53760,57783,143312,238033,277513,237558,142507,58918,0,120503,196873,236353,196398,118780,0,0,66767,120052,141742,118803,65043,0,0,0,53038,58918,53038,0,0]
def r15 : Array ℤ := #[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920,283920,329280,378000,430080,485520,544320]
def r16 : Array ℤ := #[0,0,0,21321,25655,0,0,0,18029,28085,36100,27311,17255,0,0,27834,61850,87890,61850,27060,27080,22266,36100,87615,113655,87615,36244,21906,0,28136,61300,87340,61300,27362,0,0,17805,27885,36135,27111,17031,0,0,0,30016,22456,30490,0,0]
def r17 : Array ℤ := #[0,0,0,42118,22457,0,0,0,76535,106277,110932,78148,21052,0,0,119920,175056,197736,147702,65871,0,63663,128437,206358,230473,180438,82027,1798,0,92783,159073,191238,142638,61660,0,0,28967,72172,90502,70923,18003,0,0,0,0,2520,0,0,0]
def r18 : Array ℤ := #[0,0,0,18801,18480,0,0,0,12989,15485,20980,12576,0,0,0,15234,41690,65210,41690,7285,7694,19746,20980,64935,88455,64935,18989,0,0,12851,41140,64660,41140,14762,0,0,0,7560,18330,14511,0,0,0,0,10080,0,8419,0,0]
def r19 : Array ℤ := #[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000,203280,241920]
def r20 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,(-1833),(-993),0,0,0,687,0,0,0,(-1985),0,0,(-993),0,0,0,(-382),28865,0,1527,0,0,0,(-1145),0,0,0,535,(-305),(-1145),0,0,0,0,0,31538,0,0,0]
def r21 : Array ℤ := #[408240,322560,246960,181440,126000,80640,45360,20160,5040,0,5040,20160,45360,80640,126000,181440,246960,322560,408240]
def r22 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5575,0,0,0,0,0,0,0,0,1527,0,0,0,(-1145),0,0,0,0,7102,0,0,0]
def r23 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8247,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7407,11607,14356,0,0]
def r24 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,993,4353,993,0,0]
def r25 : Array ℤ := #[0,(-840),(-1680),(-2496),(-3336),(-4176),(-5016)]
end G7R

namespace SevenRadialMass
def labels (d : ℕ) : Finset (Fin 49) := univ.filter (fun i => d ∣ i.val+1)
def mass (i : Fin 49) : ℤ := (#[49,73,81,97,85,121,91,121,111,125,89,161,85,133,141,145,81,163,85,165,147,133,93,201,85,109,111,157,49,197,49,145,121,105,127,203,49,109,117,189,49,205,49,157,171,117,49,225,91] : Array ℤ)[i.val]?.getD 0
theorem count : ∀ d : Fin 25, (labels d.val).card=49/d.val := by
  dsimp only [labels]; decide +kernel
theorem massExact (i : Fin 49) :
    (∑ d ∈ Icc 1 24, if i ∈ labels d then (d.totient:ℤ)*((labels d).card:ℤ) else 0)=mass i := by
  have cheap : ∀ j : Fin 49,
      (∑ d ∈ Icc 1 24, if d ∣ j.val+1 then (d.totient:ℤ)*((49/d:ℕ):ℤ) else 0)=mass j := by
    dsimp only [mass]; decide +kernel
  rw [← cheap i]
  apply Finset.sum_congr rfl
  intro d hd
  have le := (Finset.mem_Icc.mp hd).2
  have c : (labels d).card=49/d := count ⟨d,by omega⟩
  rw [c]
  simp only [labels,Finset.mem_filter,Finset.mem_univ,true_and]
end SevenRadialMass



/-! The seven-square Delacorte grid: a corner 48 cannot attain the target
when 24 is not its antipode. One radial price table handles all positions except
the two neighbors of the antipode. A second table and bounded original
divisor centroids close those positions, which form one square-symmetry orbit.
The radial/centroid approach and eight-pair correction are precedented; see
Magicalliuning’s DelacorteSevenCoupled and the geometric reductions of @thehalvo.
These local inequalities, physical registration and two-price certificate were
derived independently. -/
namespace SevenNearOriginalMessages
def x (s:ℕ) : ℤ := ((s/7:ℕ):ℤ)-3
def y (s:ℕ) : ℤ := ((s%7:ℕ):ℤ)-3
def r (s:ℕ) : ℤ := (x s)^2+(y s)^2
def value (a:Array ℤ) (i:ℕ) : ℤ := a[i]?.getD (-10000000)
def W : Array ℤ := #[49,73,81,97,85,121,91,121,111,125,89,161,85,133,141,145,81,163,85,165,147,133,93,201,85,109,111,157,49,197,49,145,121,105,127,203,49,109,117,189,49,205,49,157,171,117,49,225,91]
abbrev Cell := Fin 49
def st (d:ℕ) : Finset Cell := univ.filter (fun i => d ∣ i.val + 1)
def trueCost (q:Cell→Cell) (d:ℕ) : ℤ := (d.totient:ℤ)*
    ((∑ i ∈ st d, x (q i).val)^2+(∑ i ∈ st d, y (q i).val)^2)
def gross (q:Cell→Cell) : ℤ := ∑ i, value W i.val*r (q i).val
def trueScore (q:Cell→Cell) : ℤ := gross q - ∑ d ∈ Icc 1 24, trueCost q d
end SevenNearOriginalMessages




/- The cheaper radial invoice covers every case except the neighbor of the antipode. -/
open scoped BigOperators
open Finset
namespace SevenMixedOriginalObjective
abbrev C := Fin 7 × Fin 7
abbrev I := Fin 49
def px (s:C) : ℤ := 2*(s.1.val:ℤ)-6
def py (s:C) : ℤ := 2*(s.2.val:ℤ)-6
def radial (s:C) : ℤ := px s ^ 2 + py s ^ 2
def antiDist (a b:C) : ℤ := (px a+px b)^2+(py a+py b)^2
def registered (g:I→C) : ℤ :=
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7:ℤ)-1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7:ℤ)-1)
  ∑ d ∈ Icc 1 (49/2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient:ℤ) * ((s.card:ℤ) * (∑ i ∈ s, ((x i)^2 + (y i)^2)) -
       (∑ i ∈ s, x i)^2 - (∑ i ∈ s, y i)^2)

end SevenMixedOriginalObjective

open scoped BigOperators
open Finset
namespace SevenOneOriginalBoard
open SevenNearOriginalMessages
abbrev Q := Fin 49
abbrev C := Fin 7 × Fin 7
def idx (s:C) : Q := ⟨7*s.1.val+s.2.val,by have := s.1.isLt; have := s.2.isLt; omega⟩
theorem idxSep : ∀ a b:C, idx a=idx b → a=b := by
  rintro ⟨a,b⟩ ⟨c,d⟩ same
  have num : 7*a.val+b.val=7*c.val+d.val := congrArg Fin.val same
  have hb:=b.isLt
  have hd:=d.isLt
  have h1:a.val=c.val := by omega
  have h2:b.val=d.val := by omega
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)
theorem activeWeight (i:Q) : (∑ d ∈ Icc 1 24,
    if i∈st d then (d.totient:ℤ)*((st d).card:ℤ) else 0) = value W i.val := by
  have tab : ∀ j : Q, SevenRadialMass.mass j = value W j.val := by decide +kernel
  exact (SevenRadialMass.massExact i).trans (tab i)
theorem expanded (q:Q→Q) : gross q =
    ∑ d ∈ Icc 1 24, (d.totient:ℤ)*((st d).card:ℤ)*(∑ i ∈ st d, r (q i).val) := by
  unfold gross
  simp only [←activeWeight, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum]
  rw [show st d = univ.filter (fun i => i∈st d) by ext; simp]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases H:i∈st d <;> simp [H]

theorem scale (g:Q→C) : SevenMixedOriginalObjective.registered g =
    4*trueScore (fun i => idx (g i)) := by
  let q := fun i => idx (g i)
  have ex : ∀ s:C, SevenMixedOriginalObjective.px s = 2*x (idx s).val := by decide +kernel
  have ey : ∀ s:C, SevenMixedOriginalObjective.py s = 2*y (idx s).val := by decide +kernel
  have er : ∀ s:C, (SevenMixedOriginalObjective.px s)^2+(SevenMixedOriginalObjective.py s)^2=4*r (idx s).val := by decide +kernel
  change (∑ d ∈ Icc 1 24, (d.totient:ℤ)*(((st d).card:ℤ)*
      (∑ i ∈ st d, ((SevenMixedOriginalObjective.px (g i))^2+(SevenMixedOriginalObjective.py (g i))^2))-
      (∑ i ∈ st d, SevenMixedOriginalObjective.px (g i))^2-
      (∑ i ∈ st d, SevenMixedOriginalObjective.py (g i))^2)) = 4*trueScore q
  rw [trueScore,expanded,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp only [er]
  simp only [ex,ey,←Finset.mul_sum,trueCost,q]
  ring

end SevenOneOriginalBoard

section
open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
abbrev Cell := Fin 49
abbrev Seats := Cell → List Cell
def component (axis : Bool) (s : Cell) : ℕ := if axis then s.val%7 else s.val/7
theorem component_lt (a : Bool) (s : Cell) : component a s < 7 := by
  cases a <;> simp only [component,Bool.false_eq_true,if_false,if_true]
  · have := s.isLt; omega
  · omega
def listedCells (d : ℕ) : List Cell := (List.finRange 49).filter (fun i => decide (d ∣ i.val + 1))
theorem listFinsetSum (d : ℕ) (f : Cell → ℤ) :
    ((listedCells d).map f).sum = ∑ i ∈ st d,f i := by
  have nd : (listedCells d).Nodup := (List.nodup_finRange _).filter _
  have g : (listedCells d).toFinset=st d := by
    ext i
    simp [listedCells,st]
  rw [←g,List.sum_toFinset f nd]
structure Market where
  d : ℕ
  axis : Bool
  card : Cell → ℕ → ℤ
  reserve : ℕ → ℕ → ℤ
def validPath (sc : ℕ) (M : Seats) (g : Market) : List Cell → ℕ → Bool
  | [],k => (List.range (6*k+1)).all (fun u =>
      decide (g.reserve k u ≤ (sc:ℤ)*(g.d.totient:ℤ)*((u:ℤ)-3*k)^2))
  | i::js,k => (List.range (6*k+1)).all (fun u => (M i).all (fun s =>
      decide (g.reserve k u ≤ g.card i (component g.axis s)+g.reserve (k+1) (u+component g.axis s)))) &&
      validPath sc M g js (k+1)
theorem pathSound (sc : ℕ) (M : Seats) (g : Market) (q : Equiv.Perm Cell)
    (fit : ∀ i,q i∈M i) (js : List Cell) (k u : ℕ) (small : u≤6*k)
    (safe : validPath sc M g js k=true) :
    g.reserve k u ≤ (js.map (fun i => g.card i (component g.axis (q i)))).sum+
      (sc:ℤ)*(g.d.totient:ℤ)*((u:ℤ) + (js.map (fun i => (component g.axis (q i):ℤ)-3)).sum - 3*k)^2 := by
  induction js generalizing k u with
  | nil =>
    have got := of_decide_eq_true (List.all_eq_true.mp safe u (List.mem_range.mpr (by omega)))
    simpa using got
  | cons i js ih =>
    have hr := Bool.and_eq_true_iff.mp safe
    have single := List.all_eq_true.mp hr.1 u (List.mem_range.mpr (by omega))
    have edge := of_decide_eq_true (List.all_eq_true.mp single (q i) (fit i))
    have below := component_lt g.axis (q i)
    have tail := ih (k+1) (u+component g.axis (q i)) (by omega) hr.2
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one] at tail ⊢
    have ident : (u:ℤ) + (component g.axis (q i) + (-3:ℤ) +
      (js.map (fun i => (component g.axis (q i):ℤ)-3)).sum)-3*k =
      (u:ℤ)+component g.axis (q i)+(js.map (fun i => (component g.axis (q i):ℤ)-3)).sum-3*((k:ℤ)+1) := by ring
    simp only [sub_eq_add_neg] at ident tail ⊢
    rw [ident]
    linarith
def takeComponent (a : Bool) (s : Cell) := (component a s:ℤ)-3
def axisBill (g : Market) (q : Equiv.Perm Cell) : ℤ :=
  (g.d.totient:ℤ)*(∑ i ∈ st g.d,takeComponent g.axis (q i))^2
def quotedRent (g : Market) (i s : Cell) := if g.d ∣ i.val+1 then g.card i (component g.axis s) else 0
theorem billSound (sc : ℕ) (M : Seats) (g : Market) (q : Equiv.Perm Cell)
    (fit : ∀ i,q i∈M i) (safe : validPath sc M g (listedCells g.d) 0=true) :
    g.reserve 0 0 ≤ (∑i : Cell,quotedRent g i (q i))+(sc:ℤ)*axisBill g q := by
  have h := pathSound sc M g q fit (listedCells g.d) 0 0 (by decide) safe
  rw [listFinsetSum,listFinsetSum] at h
  have rent : (∑i : Cell,quotedRent g i (q i))=∑i∈st g.d,g.card i (component g.axis (q i)) := by
    simp only [quotedRent,st,Finset.sum_filter]
  rw [rent]
  simpa only [Nat.cast_zero,zero_add,mul_zero,sub_zero,takeComponent,axisBill,mul_assoc] using h
end GridPrices
end

section
open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
abbrev Book := ℕ → Bool → Option Market
def cellFee (book : Book) (d : ℕ) (a : Bool) (i s : Cell) :=
  match book d a with | none => 0 | some g => quotedRent g i s
def floorFee (book : Book) (d : ℕ) (a : Bool) :=
  match book d a with | none => 0 | some g => g.reserve 0 0
def oneTrueAxis (d : ℕ) (a : Bool) (q : Equiv.Perm Cell) : ℤ :=
  (d.totient:ℤ)*(∑ i∈st d,takeComponent a (q i))^2
theorem trueCostIsBothAxes (d : ℕ) (q : Equiv.Perm Cell) :
    oneTrueAxis d false q+oneTrueAxis d true q=trueCost q d := by
  simp only [oneTrueAxis,takeComponent,component,Bool.false_eq_true,if_false,if_true,trueCost,x,y,mul_add]
def safeEntry (sc : ℕ) (avail : Seats) (d : ℕ) (a : Bool) : Option Market → Bool
  | none => true
  | some g => decide (g.d=d ∧ g.axis=a) && validPath sc avail g (listedCells d) 0
theorem singleSafe (sc : ℕ) (avail : Seats) (book : Book) (d : ℕ) (a : Bool) (q : Equiv.Perm Cell)
    (fit : ∀ i,q i∈avail i) (ok : safeEntry sc avail d a (book d a)=true) :
    floorFee book d a ≤ (∑i : Cell,cellFee book d a i (q i))+(sc:ℤ)*oneTrueAxis d a q := by
  cases Eq : book d a with
  | none =>
    simp only [floorFee,cellFee,Eq,Finset.sum_const_zero,zero_add]
    unfold oneTrueAxis; positivity
  | some g =>
    rw [Eq] at ok
    have H := Bool.and_eq_true_iff.mp ok
    obtain ⟨hd,ha⟩ := of_decide_eq_true H.1
    have safe : validPath sc avail g (listedCells g.d) 0=true := by simpa only [hd] using H.2
    have R := billSound sc avail g q fit safe
    simpa only [floorFee,cellFee,Eq,oneTrueAxis,axisBill,hd,ha] using R
def totalRent (book : Book) (i s : Cell) : ℤ :=
  ∑ d∈Icc 1 24,(cellFee book d false i s+cellFee book d true i s)
def totalFloor (book : Book) : ℤ :=
  ∑ d∈Icc 1 24,(floorFee book d false+floorFee book d true)
theorem allBills (sc : ℕ) (avail : Seats) (book : Book) (q : Equiv.Perm Cell)
    (fit : ∀ i,q i∈avail i) (safe : ∀d∈Icc 1 24,∀ a,safeEntry sc avail d a (book d a)=true) :
    totalFloor book ≤ (∑i : Cell,totalRent book i (q i))+(sc:ℤ)*∑ d∈Icc 1 24,trueCost q d := by
  have one (d : ℕ) (hd : d∈Icc 1 24) : floorFee book d false+floorFee book d true ≤
      (∑ i : Cell,(cellFee book d false i (q i)+cellFee book d true i (q i)))+
      (sc:ℤ)*trueCost q d := by
    have h := add_le_add (singleSafe sc avail book d false q fit (safe d hd false))
      (singleSafe sc avail book d true q fit (safe d hd true))
    rw [←trueCostIsBothAxes,Finset.sum_add_distrib,mul_add]
    linarith
  unfold totalFloor totalRent
  calc
    _ ≤ ∑ d∈Icc 1 24,((∑ i : Cell,(cellFee book d false i (q i)+cellFee book d true i (q i)))+
      (sc:ℤ)*trueCost q d) := Finset.sum_le_sum one
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
theorem trueBoardUpper (sc : ℕ) (avail : Seats) (book : Book) (row col : Cell → ℤ) (bound : ℤ)
    (safe : ∀ d ∈ Icc 1 24,∀ a,safeEntry sc avail d a (book d a)=true)
    (point : ∀i,∀s∈avail i,(sc:ℤ)*value W i.val*r s.val+totalRent book i s ≤ row i+col s)
    (number : (∑i,row i)+(∑s,col s)-totalFloor book < (sc:ℤ)*(bound+1)) (pos : 0<(sc:ℤ))
    (q : Equiv.Perm Cell) (fit : ∀i,q i∈avail i) : trueScore q ≤ bound := by
  have A := allBills sc avail book q fit safe
  have B := Finset.sum_le_sum (s:=univ) (fun i _ => point i (q i) (fit i))
  have C : (∑i,col (q i))=∑i,col i := Equiv.sum_comp q col
  simp only [Finset.sum_add_distrib,C] at B
  have R : (∑i : Cell,(sc:ℤ)*value W i.val*r (q i).val)=(sc:ℤ)*gross q := by
    simp only [gross,Finset.mul_sum,mul_assoc]
  rw [R] at B
  have endPay : (sc:ℤ)*trueScore q < (sc:ℤ)*(bound+1) := by
    unfold trueScore
    rw [mul_sub]
    linarith
  have H := lt_of_mul_lt_mul_left endPay (le_of_lt pos)
  omega
end GridPrices
end

section
open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
abbrev ProjectionMenu := Bool → Cell → List ℕ
def compressedPath (sc : ℕ) (p : ProjectionMenu) (g : Market) : List Cell → ℕ → Bool
  | [],k => (List.range (6*k+1)).all (fun u =>
      decide (g.reserve k u ≤ (sc:ℤ)*(g.d.totient:ℤ)*((u:ℤ)-3*k)^2))
  | i::js,k => (List.range (6*k+1)).all (fun u => (p g.axis i).all (fun c =>
      decide (g.reserve k u ≤ g.card i c+g.reserve (k+1) (u+c)))) &&
      compressedPath sc p g js (k+1)
theorem projectionPathSound (sc : ℕ) (p : ProjectionMenu) (M : Seats) (g : Market)
    (project : ∀ a i s,s∈M i → component a s∈p a i) (js : List Cell) (k : ℕ)
    (ok : compressedPath sc p g js k=true) : validPath sc M g js k=true := by
  induction js generalizing k with
  | nil => exact ok
  | cons i js ih =>
    have got := Bool.and_eq_true_iff.mp ok
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_,ih (k+1) got.2⟩
    apply List.all_eq_true.mpr
    intro u hu
    apply List.all_eq_true.mpr
    intro s hs
    exact List.all_eq_true.mp (List.all_eq_true.mp got.1 u hu)
      (component g.axis s) (project g.axis i s hs)
def compressedEntry (sc : ℕ) (p : ProjectionMenu) (d : ℕ) (a : Bool) : Option Market → Bool
  | none => true
  | some g => decide (g.d=d ∧ g.axis=a) && compressedPath sc p g (listedCells d) 0
theorem projectionEntrySound (sc : ℕ) (p : ProjectionMenu) (M : Seats)
    (project : ∀ a i s,s∈M i → component a s∈p a i) (d : ℕ) (a : Bool) (g : Option Market)
    (ok : compressedEntry sc p d a g=true) : safeEntry sc M d a g=true := by
  cases g with
  | none => rfl
  | some g =>
    have split := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨split.1,projectionPathSound sc p M g project (listedCells d) 0 split.2⟩
end GridPrices
end

section
open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
/-- Each row function posts an unrestricted, integral rent for a physical chair.
The exact enumerator charges a real two-dimensional squared centroid at its leaf. -/
def jointCheck (M : Seats) (fee : Cell → Cell → ℤ) (p cut : ℤ) :
    List Cell → List Cell → ℤ → ℤ → ℤ → Bool
  | [],_,x,y,c => decide (cut≤c+p*(x^2+y^2))
  | i::js,occupied,x,y,c => (M i).all fun s =>
    decide (s∈occupied) ||
      jointCheck M fee p cut js (s::occupied)
        (x+takeComponent false s) (y+takeComponent true s) (c+fee i s)
theorem jointPhysicalPath (M : Seats) (fee : Cell → Cell → ℤ) (p cut : ℤ)
    (q : Equiv.Perm Cell) (fit : ∀i,q i∈M i)
    (js occupied : List Cell) (x y c : ℤ) (unique : js.Nodup)
    (available : ∀j∈js,q j∉occupied)
    (h : jointCheck M fee p cut js occupied x y c=true) :
    cut ≤ c+(js.map (fun i => fee i (q i))).sum+
      p*((x+(js.map (fun i => takeComponent false (q i))).sum)^2+
         (y+(js.map (fun i => takeComponent true (q i))).sum)^2) := by
  induction js generalizing occupied x y c with
  | nil => simpa [jointCheck] using h
  | cons i js ih =>
    have step := List.all_eq_true.mp h (q i) (fit i)
    have fresh : q i∉occupied := available i (by simp)
    simp only [decide_eq_false fresh,Bool.false_or] at step
    have nd := List.nodup_cons.mp unique
    have remain : ∀j∈js,q j∉q i::occupied := by
      intro j hj hq
      rcases List.mem_cons.mp hq with e|e
      · exact nd.1 (q.injective e ▸ hj)
      · exact available j (by simp [hj]) e
    have recurBound := ih (q i::occupied) (x+takeComponent false (q i))
      (y+takeComponent true (q i)) (c+fee i (q i)) nd.2 remain step
    simpa only [List.map_cons,List.sum_cons,add_assoc] using recurBound
theorem trueJointDivisor (sc d : ℕ) (M : Seats) (fee : Cell → Cell → ℤ) (cut : ℤ)
    (q : Equiv.Perm Cell) (fit : ∀i,q i∈M i)
    (h : jointCheck M fee ((sc:ℤ)*(d.totient:ℤ)) cut (listedCells d) [] 0 0 0=true) :
    cut ≤ (∑i∈st d,fee i (q i))+(sc:ℤ)*trueCost q d := by
  have nd : (listedCells d).Nodup := (List.nodup_finRange _).filter _
  have g := jointPhysicalPath M fee ((sc:ℤ)*(d.totient:ℤ)) cut q fit (listedCells d) []
    0 0 0 nd (by simp) h
  simp only [listFinsetSum,zero_add] at g
  simpa only [trueCost,takeComponent,component,Bool.false_eq_true,if_false,if_true,
    SevenNearOriginalMessages.x,SevenNearOriginalMessages.y,mul_assoc] using g
end GridPrices
end

section
open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
structure JointOffer where
  rent : Cell → Cell → ℤ
  reserve : ℤ
abbrev JointBook := ℕ → Option JointOffer
def mixedRent (book : Book) (joint : JointBook) (d : ℕ) (i s : Cell) : ℤ :=
  match joint d with
  | none => cellFee book d false i s+cellFee book d true i s
  | some g => if i∈st d then g.rent i s else 0
def mixedFloor (book : Book) (joint : JointBook) (d : ℕ) : ℤ :=
  match joint d with
  | none => floorFee book d false+floorFee book d true
  | some g => g.reserve
def mixedPaid (sc : ℕ) (M : Seats) (book : Book) (joint : JointBook) (d : ℕ) :=
  match joint d with
  | none => safeEntry sc M d false (book d false) && safeEntry sc M d true (book d true)
  | some g => jointCheck M g.rent ((sc:ℤ)*(d.totient:ℤ)) g.reserve (listedCells d) [] 0 0 0
theorem singleMixed (sc : ℕ) (M : Seats) (book : Book) (joint : JointBook) (d : ℕ)
    (q : Equiv.Perm Cell) (fit : ∀ i,q i∈M i) (paid : mixedPaid sc M book joint d=true) :
    mixedFloor book joint d ≤ (∑i,mixedRent book joint d i (q i))+(sc:ℤ)*trueCost q d := by
  cases eqj : joint d with
  | none =>
    simp only [mixedPaid,eqj,Bool.and_eq_true] at paid
    simp only [mixedFloor,mixedRent,eqj,Finset.sum_add_distrib,←trueCostIsBothAxes,mul_add]
    have p := singleSafe sc M book d false q fit paid.1
    have r := singleSafe sc M book d true q fit paid.2
    linarith
  | some g =>
    simp only [mixedPaid,eqj] at paid
    have p := trueJointDivisor sc d M g.rent g.reserve q fit paid
    simpa [mixedRent,mixedFloor,eqj,Finset.sum_ite_mem] using p
def mixedTotalRent (book : Book) (joint : JointBook) (i s : Cell) : ℤ :=
  ∑d∈Icc 1 24,mixedRent book joint d i s
def mixedTotalFloor (book : Book) (joint : JointBook) : ℤ :=
  ∑d∈Icc 1 24,mixedFloor book joint d
theorem mixedAllBills (sc : ℕ) (M : Seats) (book : Book) (joint : JointBook) (q : Equiv.Perm Cell)
    (fit : ∀i,q i∈M i) (safe : ∀d∈Icc 1 24,mixedPaid sc M book joint d=true) :
    mixedTotalFloor book joint ≤ (∑i,mixedTotalRent book joint i (q i))+
      (sc:ℤ)*∑d∈Icc 1 24,trueCost q d := by
  unfold mixedTotalFloor mixedTotalRent
  calc
    _ ≤ ∑d∈Icc 1 24,((∑i,mixedRent book joint d i (q i))+(sc:ℤ)*trueCost q d) :=
      Finset.sum_le_sum (fun d hd => singleMixed sc M book joint d q fit (safe d hd))
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
theorem mixedBoardUpper (sc : ℕ) (avail : Seats) (book : Book) (joint : JointBook) (row col : Cell → ℤ) (bound : ℤ)
    (safe : ∀ d ∈ Icc 1 24,mixedPaid sc avail book joint d=true)
    (point : ∀i,∀s∈avail i,(sc:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ row i+col s)
    (number : (∑i,row i)+(∑s,col s)-mixedTotalFloor book joint < (sc:ℤ)*(bound+1)) (pos : 0<(sc:ℤ))
    (q : Equiv.Perm Cell) (fit : ∀i,q i∈avail i) : trueScore q ≤ bound := by
  have A := mixedAllBills sc avail book joint q fit safe
  have B := Finset.sum_le_sum (s:=univ) (fun i _ => point i (q i) (fit i))
  have C : (∑i,col (q i))=∑i,col i := Equiv.sum_comp q col
  simp only [Finset.sum_add_distrib,C] at B
  have R : (∑i : Cell,(sc:ℤ)*value W i.val*r (q i).val)=(sc:ℤ)*gross q := by
    simp only [gross,Finset.mul_sum,mul_assoc]
  rw [R] at B
  have endPay : (sc:ℤ)*trueScore q < (sc:ℤ)*(bound+1) := by
    unfold trueScore
    rw [mul_sub]
    linarith
  have H := lt_of_mul_lt_mul_left endPay (le_of_lt pos)
  omega
end GridPrices
end

section
open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
theorem integerQuadraticAtItsDiscreteMinimum (weight p k : ℤ)
    (pos : 0 ≤ weight)
    (left : weight*(2*k-1)+p ≤ 0) (right : 0 ≤ weight*(2*k+1)+p) (z : ℤ) :
    weight*k^2+p*k ≤ weight*z^2+p*z := by
  by_cases same : z=k
  · rw [same]
  by_cases h : k<z
  · have e : 2*k+1 ≤ z+k := by omega
    have r := mul_le_mul_of_nonneg_left e pos
    have f : 0 ≤ weight*(z+k)+p := by linarith
    have t := mul_nonneg (sub_nonneg.mpr (le_of_lt h)) f
    nlinarith
  · have e : z+k ≤ 2*k-1 := by omega
    have r := mul_le_mul_of_nonneg_left e pos
    have f : weight*(z+k)+p ≤ 0 := by linarith
    have t := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (le_of_not_gt h)) f
    nlinarith

end GridPrices
end

open Finset SevenNearOriginalMessages
open scoped BigOperators
namespace GridPrices
/-- Lines on a divisor centroid have no dynamic-program states: the true
integer square supports every partial sum, irrespective of allowed chairs. -/
def linearPostedMarket (d : ℕ) (a : Bool) (slope deposit : ℤ) : Market :=
  ⟨d,a,fun _ u => (-slope)*((u:ℤ)-3),
    fun k u => deposit+slope*((u:ℤ)-3*(k:ℤ))⟩
theorem straightPriceValid (sc d : ℕ) (proj : ProjectionMenu) (a : Bool)
    (slope deposit center : ℤ)
    (left : (sc:ℤ)*(d.totient:ℤ)*(2*center-1)-slope ≤ 0)
    (right : 0 ≤ (sc:ℤ)*(d.totient:ℤ)*(2*center+1)-slope)
    (atCenter : deposit ≤ (sc:ℤ)*(d.totient:ℤ)*center^2-slope*center)
    (js : List Cell) (k : ℕ) :
    compressedPath sc proj (linearPostedMarket d a slope deposit) js k=true := by
  induction js generalizing k with
  | nil =>
    apply List.all_eq_true.mpr
    intro u _
    apply decide_eq_true
    let z : ℤ := (u:ℤ)-3*(k:ℤ)
    change deposit+slope*z ≤ (sc:ℤ)*(d.totient:ℤ)*z^2
    have H := integerQuadraticAtItsDiscreteMinimum ((sc:ℤ)*(d.totient:ℤ)) (-slope) center
      (by positivity) (by linarith) (by linarith) z
    linarith
  | cons i js ih =>
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_,ih (k+1)⟩
    apply List.all_eq_true.mpr
    intro u _
    apply List.all_eq_true.mpr
    intro c _
    apply decide_eq_true
    change deposit+slope*((u:ℤ)-3*(k:ℤ)) ≤ -slope*((c:ℤ)-3)+
      (deposit+slope*(((u+c:ℕ):ℤ)-3*((k+1:ℕ):ℤ)))
    push_cast
    apply le_of_eq
    ring
theorem straightPriceReceipt (sc d : ℕ) (proj : ProjectionMenu) (a : Bool)
    (slope deposit center : ℤ)
    (left : (sc:ℤ)*(d.totient:ℤ)*(2*center-1)-slope ≤ 0)
    (right : 0 ≤ (sc:ℤ)*(d.totient:ℤ)*(2*center+1)-slope)
    (atCenter : deposit ≤ (sc:ℤ)*(d.totient:ℤ)*center^2-slope*center) :
    compressedEntry sc proj d a (some (linearPostedMarket d a slope deposit))=true := by
  apply Bool.and_eq_true_iff.mpr
  exact ⟨decide_eq_true ⟨rfl,rfl⟩,straightPriceValid sc d proj a slope deposit center left right atCenter _ _⟩
end GridPrices

open Finset SevenNearOriginalMessages
open scoped BigOperators
namespace GridPrices
def genuineDivisorStatement (sc : ℕ) (avail : Seats) (book : Book) (joint : JointBook) (d : ℕ) :=
  ∀ q : Equiv.Perm Cell,(∀ i,q i∈avail i) →
    mixedFloor book joint d≤(∑i,mixedRent book joint d i (q i))+(sc:ℤ)*trueCost q d
end GridPrices

section
open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
structure SeatRule where
  label : Cell
  seat : Cell
  must : Bool
def livesIn (q : Equiv.Perm Cell) (v : SeatRule) : Prop := if v.must then q v.label=v.seat else q v.label≠v.seat
def permits (v : SeatRule) (i s : Cell) : Bool := if i=v.label then if v.must then decide (s=v.seat) else decide (s≠v.seat) else if v.must then decide (s≠v.seat) else true
theorem permitted (q : Equiv.Perm Cell) (v : SeatRule) (ok : livesIn q v) (i : Cell) : permits v i (q i)=true := by
  rcases v with ⟨j,s,b⟩
  cases b <;> by_cases e : i=j
  · subst i; simpa [permits,livesIn] using ok
  · simp [permits,e]
  · subst i; simpa [permits,livesIn] using ok
  · have eq : q j=s := by simpa [livesIn] using ok
    have ne : q i≠s := fun H => e (q.injective (H.trans eq.symm))
    simp [permits,e,ne]
end GridPrices
end

section
open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
theorem admittedByRealRules (rules : List SeatRule) (M : Seats)
    (test : (List.finRange 49).all (fun i => (List.finRange 49).all (fun s =>
      !(rules).all (fun v => permits v i s) || decide (s ∈ M i)))=true)
    (q : Equiv.Perm Cell) (ok : ∀v∈rules,livesIn q v) (i : Cell) : q i∈M i := by
  have a := List.all_eq_true.mp (List.all_eq_true.mp test i (List.mem_finRange i)) (q i) (List.mem_finRange (q i))
  have b : (rules).all (fun v => permits v i (q i))=true :=
    List.all_eq_true.mpr (fun v hv => permitted q v (ok v hv) i)
  simpa only [b,Bool.not_true,Bool.false_or,decide_eq_true_eq] using a

def compressedMixedBill (sc : ℕ) (p : ProjectionMenu) (M : Seats)
    (book : Book) (joint : JointBook) (d : ℕ) :=
  match joint d with
  | none => compressedEntry sc p d false (book d false) && compressedEntry sc p d true (book d true)
  | some g => jointCheck M g.rent ((sc:ℤ)*(d.totient:ℤ)) g.reserve (listedCells d) [] 0 0 0
theorem compactMixedSound (sc : ℕ) (p : ProjectionMenu) (M : Seats)
    (book : Book) (joint : JointBook) (d : ℕ)
    (project : ∀ a i s,s∈M i → component a s∈p a i)
    (ok : compressedMixedBill sc p M book joint d=true) :
    mixedPaid sc M book joint d=true := by
  cases h : joint d with
  | none =>
    simp only [compressedMixedBill,h,Bool.and_eq_true] at ok
    simp only [mixedPaid,h,Bool.and_eq_true]
    exact ⟨projectionEntrySound sc p M project _ _ _ ok.1,projectionEntrySound sc p M project _ _ _ ok.2⟩
  | some g => simpa only [mixedPaid,compressedMixedBill,h] using ok
end GridPrices
end

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
/-- Each complete tuple is visited once. No two actual tiles share a chair.
Any one of the recorded individual rebates must be met by the true group. -/
def jointMaxCheck (M : Seats) (fee credit : Cell → Cell → ℤ) (p cut : ℤ) :
    List Cell → List Cell → ℤ → ℤ → ℤ → ℤ → Bool
  | [],_,x,y,c,best => decide (cut+best ≤ c+p*(x^2+y^2))
  | i::js,occupied,x,y,c,best => (M i).all fun s =>
    decide (s∈occupied) ||
      jointMaxCheck M fee credit p cut js (s::occupied)
        (x+takeComponent false s) (y+takeComponent true s) (c+fee i s)
        (max best (credit i s))

theorem allCreditsOnActualPath (M : Seats) (fee credit : Cell → Cell → ℤ) (p cut : ℤ)
    (q : Equiv.Perm Cell) (fit : ∀i,q i∈M i)
    (js occupied : List Cell) (x y c best wanted : ℤ) (unique : js.Nodup)
    (available : ∀j∈js,q j∉occupied)
    (supports : wanted≤best ∨ ∃j∈js,wanted≤credit j (q j))
    (ok : jointMaxCheck M fee credit p cut js occupied x y c best=true) :
    cut+wanted ≤ c+(js.map (fun i => fee i (q i))).sum+
      p*((x+(js.map (fun i => takeComponent false (q i))).sum)^2+
         (y+(js.map (fun i => takeComponent true (q i))).sum)^2) := by
  induction js generalizing occupied x y c best with
  | nil =>
    have w : wanted≤best := by simpa using supports
    have chk : cut+best≤c+p*(x^2+y^2) := of_decide_eq_true ok
    simp only [List.map_nil,List.sum_nil,add_zero]
    linarith
  | cons i js ih =>
    have step := List.all_eq_true.mp ok (q i) (fit i)
    have fresh : q i∉occupied := available i (by simp)
    simp only [decide_eq_false fresh,Bool.false_or] at step
    have nd := List.nodup_cons.mp unique
    have remain : ∀j∈js,q j∉q i::occupied := by
      intro j hj hq
      rcases List.mem_cons.mp hq with e|e
      · exact nd.1 (q.injective e ▸ hj)
      · exact available j (by simp [hj]) e
    have bound : wanted ≤ max best (credit i (q i)) ∨ ∃j∈js,wanted≤credit j (q j) := by
      rcases supports with hu|⟨j,hj,hv⟩
      · exact Or.inl (le_trans hu (le_max_left _ _))
      · rcases List.mem_cons.mp hj with eq|other
        · subst j; exact Or.inl (le_trans hv (le_max_right _ _))
        · exact Or.inr ⟨j,other,hv⟩
    have g := ih (q i::occupied) (x+takeComponent false (q i))
      (y+takeComponent true (q i)) (c+fee i (q i)) (max best (credit i (q i)))
      nd.2 remain bound step
    simpa only [List.map_cons,List.sum_cons,add_assoc] using g

theorem singleDivisorAllSelectedSeatRebates (sc d : ℕ) (avail : Seats) (book : Book) (joint : JointBook)
    (g : JointOffer) (hg : joint d=some g) (credit : Cell → Cell → ℤ)
    (h : jointMaxCheck avail g.rent credit ((sc:ℤ)*(d.totient:ℤ)) g.reserve
      (listedCells d) [] 0 0 0 0=true) (q : Equiv.Perm Cell) (fit : ∀j,q j∈avail j)
    (wanted : ℤ) (matchOne : wanted≤0 ∨ ∃j∈listedCells d,wanted≤credit j (q j)) :
    mixedFloor book joint d+wanted ≤ (∑j,mixedRent book joint d j (q j))+(sc:ℤ)*trueCost q d := by
  have nd : (listedCells d).Nodup := (List.nodup_finRange _).filter _
  have g₁ := allCreditsOnActualPath avail g.rent credit ((sc:ℤ)*(d.totient:ℤ)) g.reserve
    q fit (listedCells d) [] 0 0 0 0 wanted nd (by simp) matchOne h
  simp only [listFinsetSum,zero_add] at g₁
  simpa only [mixedFloor,mixedRent,hg,Finset.sum_ite_mem,Finset.univ_inter,
    trueCost,takeComponent,component,Bool.false_eq_true,if_false,if_true,
    SevenNearOriginalMessages.x,SevenNearOriginalMessages.y,mul_assoc] using g₁
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
/-- Reduce the physical rent paid on at most one label. Anyone actually using
that label and chair must fund the additional amount in this same divisor. -/
def billLessOne (fee : Cell → Cell → ℤ) (i : Cell) (repay : Cell → ℤ) (j s : Cell) : ℤ :=
  fee j s - (if j=i then repay s else 0)

theorem oneLocalJointRebate (sc d : ℕ) (avail : Seats) (book : Book) (joint : JointBook)
    (g : JointOffer) (hg : joint d=some g) (i : Cell) (hi : i∈st d) (repay : Cell → ℤ)
    (paid : jointCheck avail (billLessOne g.rent i repay) ((sc:ℤ)*(d.totient:ℤ)) g.reserve
      (listedCells d) [] 0 0 0=true) (q : Equiv.Perm Cell) (fit : ∀j,q j∈avail j) :
    mixedFloor book joint d+repay (q i) ≤ (∑j,mixedRent book joint d j (q j))+(sc:ℤ)*trueCost q d := by
  have H := trueJointDivisor sc d avail (billLessOne g.rent i repay) g.reserve q fit paid
  have pay : (∑j∈st d, (if j=i then repay (q j) else 0))=repay (q i) := by simp [hi]
  simp only [billLessOne, Finset.sum_sub_distrib, pay] at H
  simp only [mixedFloor,mixedRent,hg, Finset.sum_ite_mem, Finset.univ_inter]
  linarith

theorem everySeatPaysOneDivisorAndItsActualMatchingSlack (sc : ℕ) (avail : Seats) (book : Book) (joint : JointBook)
    (row col : Cell → ℤ) (bound : ℤ)
    (safe : ∀ d ∈ Icc 1 24,genuineDivisorStatement sc avail book joint d)
    (point : ∀i,∀s∈avail i,(sc:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ row i+col s)
    (pos : 0<(sc:ℤ)) (q : Equiv.Perm Cell) (fit : ∀ i,q i∈avail i) (above : bound < trueScore q) (i : Cell)
    (d₀ : ℕ) (hd₀ : d₀ ∈ Icc 1 24) (rebate : ℤ)
    (special : mixedFloor book joint d₀+rebate ≤
      (∑j,mixedRent book joint d₀ j (q j))+(sc:ℤ)*trueCost q d₀) :
    rebate + row i + col (q i) - ((sc:ℤ)*value W i.val*r (q i).val+mixedTotalRent book joint i (q i))
    ≤ (∑j,row j)+(∑s,col s)-mixedTotalFloor book joint-(sc:ℤ)*(bound+1) := by
  let earnings : Cell → ℤ := fun j => (sc:ℤ)*value W j.val*r (q j).val+mixedTotalRent book joint j (q j)
  let row2 : Cell → ℤ := fun j => if j=i then earnings i-col (q i) else row j
  have P : ∀ j,earnings j ≤ row2 j+col (q j) := by
    intro j
    by_cases h : j=i
    · subst j
      simp [row2]
    · simpa [row2,h,earnings] using point j (q j) (fit j)
  have A : mixedTotalFloor book joint+rebate ≤ (∑j,mixedTotalRent book joint j (q j))+
      (sc:ℤ)*∑d∈Icc 1 24,trueCost q d := by
    have H (d : ℕ) (hd : d∈Icc 1 24) :
        mixedFloor book joint d+(if d=d₀ then rebate else 0) ≤
          (∑j,mixedRent book joint d j (q j))+(sc:ℤ)*trueCost q d := by
      by_cases eq : d=d₀
      · subst d; simpa using special
      · simpa [eq] using safe d hd q fit
    have S := Finset.sum_le_sum H
    have e : (∑d∈Icc 1 24,(if d=d₀ then rebate else 0))=rebate := by simp [hd₀]
    simp only [Finset.sum_add_distrib,e,← Finset.mul_sum] at S
    unfold mixedTotalFloor mixedTotalRent
    calc
      _ ≤ _ := S
      _ = _ := by congr 1; exact Finset.sum_comm
  have B := Finset.sum_le_sum (s:=univ) (fun j _ => P j)
  have C : (∑j,col (q j))=∑j,col j := Equiv.sum_comp q col
  have S2 : (∑j,row2 j)=(∑j,row j)+(earnings i-col (q i)-row i) := by
    have pt (j : Cell) : row2 j=row j+(if j=i then earnings i-col (q i)-row i else 0) := by
      by_cases h : j=i
      · subst j
        simp [row2]
      · simp [row2,h]
    simp_rw [pt]
    simp [Finset.sum_add_distrib]
  simp only [earnings,Finset.sum_add_distrib,C,S2] at B
  have R : (∑j : Cell,(sc:ℤ)*value W j.val*r (q j).val)=(sc:ℤ)*gross q := by
    simp only [gross,Finset.mul_sum,mul_assoc]
  rw [R] at B
  have bound' : bound+1≤trueScore q := by omega
  have best := mul_le_mul_of_nonneg_left bound' pos.le
  unfold trueScore at best
  rw [mul_sub] at best
  linarith
end GridPrices

open Finset SevenNearOriginalMessages
open scoped BigOperators
namespace GridPrices
abbrev Credits := ℕ → Cell → Cell → ℤ
def actualPaidCredit (sc : ℕ) (p : ProjectionMenu) (M : Seats)
    (book : Book) (joint : JointBook) (cr : Credits) (d : ℕ) : Bool :=
  match joint d with
  | none => compressedMixedBill sc p M book joint d
  | some g => jointMaxCheck M g.rent (cr d) ((sc:ℤ)*(d.totient:ℤ)) g.reserve (listedCells d) [] 0 0 0 0
def claimOneCredit (joint : JointBook) (cr : Credits) (d : ℕ) (i s : Cell) :=
  match joint d with
  | none => (0:ℤ)
  | some _ => if i∈listedCells d then cr d i s else 0
theorem physicalLedger (sc : ℕ) (p : ProjectionMenu) (M : Seats) (book : Book) (joint : JointBook)
    (cr : Credits) (d : ℕ) (project : ∀ a i s,s∈M i → component a s∈p a i)
    (paid : actualPaidCredit sc p M book joint cr d=true) (q : Equiv.Perm Cell) (fit : ∀i,q i∈M i)
    (wanted : ℤ) (whenNone : joint d=none → wanted≤0)
    (occurs : wanted≤0 ∨ ∃i∈listedCells d,wanted≤cr d i (q i)) :
    mixedFloor book joint d+wanted ≤ (∑j,mixedRent book joint d j (q j))+(sc:ℤ)*trueCost q d := by
  cases h : joint d with
  | none =>
    have ok : compressedMixedBill sc p M book joint d=true := by simpa only [actualPaidCredit,h] using paid
    have H := singleMixed sc M book joint d q fit (compactMixedSound sc p M book joint d project ok)
    have z := whenNone h
    linarith
  | some g =>
    apply singleDivisorAllSelectedSeatRebates sc d M book joint g h (cr d) _ q fit wanted occurs
    simpa only [actualPaidCredit,h] using paid
theorem highBoardFitsNextActualMenu (sc : ℕ) (p : ProjectionMenu) (M next : Seats)
    (book : Book) (joint : JointBook) (cr : Credits) (row col : Cell → ℤ) (id : Cell → Cell → ℕ)
    (target room : ℤ) (project : ∀ a i s,s∈M i → component a s∈p a i)
    (paid : ∀ d ∈ Icc 1 24,actualPaidCredit sc p M book joint cr d=true)
    (funded : ∀i,∀s∈M i,(sc:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s≤row i+col s)
    (roomEq : (∑j,row j)+(∑s,col s)-mixedTotalFloor book joint-(sc:ℤ)*(target+1)=room)
    (gates : ∀i,∀s∈M i,s∉next i → id i s∈Icc 1 24 ∧
       room < claimOneCredit joint cr (id i s) i s+row i+col s-
         ((sc:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s))
    (pos : 0<(sc:ℤ)) (q : Equiv.Perm Cell) (fit : ∀i,q i∈M i)
    (big : target<trueScore q) (i : Cell) : q i∈next i := by
  by_contra miss
  let d := id i (q i)
  let want := claimOneCredit joint cr d i (q i)
  have e := gates i (q i) (fit i) miss
  have hd : d∈Icc 1 24 := e.1
  have safe : ∀ n∈Icc 1 24,genuineDivisorStatement sc M book joint n := by
    intro n hn v hv
    simpa only [add_zero] using physicalLedger sc p M book joint cr n project (paid n hn) v hv 0
      (fun _ => le_rfl) (Or.inl le_rfl)
  have wnone : joint d=none → want≤0 := by intro h; simp [want,claimOneCredit,h]
  have wocc : want≤0 ∨ ∃k∈listedCells d,want≤cr d k (q k) := by
    cases h : joint d with
    | none => exact Or.inl (wnone h)
    | some g =>
      by_cases mem : i∈listedCells d
      · exact Or.inr ⟨i,mem,by simp [want,claimOneCredit,h,mem]⟩
      · exact Or.inl (by simp [want,claimOneCredit,h,mem])
  have spec := physicalLedger sc p M book joint cr d project (paid d hd) q fit want wnone wocc
  have small := everySeatPaysOneDivisorAndItsActualMatchingSlack sc M book joint row col target
    safe funded pos q fit big i d hd want spec
  rw [roomEq] at small
  exact (not_lt_of_ge small) e.2
end GridPrices

open Finset SevenNearOriginalMessages
namespace GridPrices
def everyActualRow (f : Cell → Bool) (p : Fin 7) : Bool :=
  (List.finRange 7).all fun k => f ⟨7*p.val+k.val, by have := p.isLt; have := k.isLt; omega⟩

theorem coveredBySevenActualRows (f : Cell → Bool)
    (allRows : ∀ p : Fin 7,everyActualRow f p=true) (i : Cell) : f i=true := by
  let p : Fin 7 := ⟨i.val/7,by have := i.isLt; omega⟩
  let k : Fin 7 := ⟨i.val%7,Nat.mod_lt _ (by decide)⟩
  have H := List.all_eq_true.mp (allRows p) k (List.mem_finRange k)
  have e : (⟨7*p.val+k.val, by have := p.isLt; have := k.isLt; omega⟩ : Cell)=i := by
    apply Fin.ext
    dsimp [p,k]
    omega
  simpa only [e] using H
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
def permittedChairs : Array (List Cell) := #[[2,3,4,8,9,10,11,12,15,16,17,18,19,20,21,22,23,24,25,26,27,29,30,31,32,33,36,37,38,39,40,44,45,46],[28],[35],[43],[47],[5],[34],[48],[41],[13],[6],[1],[42],[14],[7],[0]]
def seatRow : Array ℕ := #[0,0,0,0,0,0,0,0,0,1,0,2,0,0,0,0,0,3,0,4,5,6,0,7,0,0,0,8,0,9,0,0,0,0,0,10,0,0,0,11,0,12,0,13,14,0,0,15,0]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[0,1,2,3,4,5,6],[4],[5],[6],[0],[1],[2]]
def viewRow : Array ℕ := #[0,0,0,0,0,0,0,0,0,1,0,2,0,0,0,0,0,3,0,3,4,1,0,3,0,0,0,2,0,5,0,0,0,0,0,4,0,0,0,4,0,3,0,6,5,0,0,4,0,0,0,0,0,0,0,0,0,0,4,0,4,0,0,0,0,0,5,0,2,2,3,0,3,0,0,0,3,0,3,0,0,0,0,0,3,0,0,0,5,0,4,0,4,4,0,0,4,0]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => 275*((u:ℤ)-3),fun k u => 0+(-275)*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a4v0Fees : Array (Array ℤ) := #[#[0,(-840),(-1656),(-2496),(-804),59,19265],G7R.r25,#[0,0,0,0,0,0,0],G7R.r25,#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],G7R.r25,#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a4v0Reserve : Array (Array ℤ) := #[#[(-10032)],#[(-10032),(-9192),(-8376),(-7536),(-6696),(-5856),(-5040)],#[(-10032),(-9192),(-8352),(-7512),(-6696),(-5856),(-5016),(-4176),(-3360),(-2520),(-1680),(-840),0],#[10968,3408,(-2472),(-6672),(-9192),(-10032),(-9192),(-8352),(-7512),(-6696),(-5856),(-5016),(-4176),(-3360),(-2520),(-1680),(-840),0,840],#[96624,78984,63024,48744,36144,25224,15984,8424,2544,(-1656),(-4176),(-5016),(-4176),(-3336),(-2496),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160],#[237744,210024,183984,159624,136944,115944,96624,78984,63024,48744,36144,25224,15984,8424,2544,(-1656),(-4176),(-5016),(-4176),(-3336),(-2496),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160],#[439344,401544,365424,330984,298224,267144,237744,210024,183984,159624,136944,115944,96624,78984,63024,48744,36144,25224,15984,8424,2544,(-1656),(-4176),(-5016),(-4176),(-3336),(-2496),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160],#[653544,607344,562824,519984,478824,439344,401544,365424,330984,298224,267144,237744,210024,183984,159624,136944,115944,96624,78984,63024,48744,36144,25224,15984,8424,2544,(-1656),(-4176),(-5016),(-4176),(-3336),(-2496),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160,53760],G7R.r12,G7R.r8,G7R.r6,G7R.r2,G7R.r1]
def a4v0 : Market := ⟨4,false,fun i u => ((a4v0Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a4v1Fees : Array (Array ℤ) := #[#[0,(-840),(-1680),(-2520),(-2454),(-1614),17867],#[0,(-251),(-1680),(-2520),(-3360),(-4200),(-5040)],#[0,0,0,0,0,0,0],#[0,(-840),(-1680),(-2520),(-3360),(-4200),(-5040)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,(-840),(-1680),(-2520),(-3360),(-4200),(-5040)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a4v1Reserve : Array (Array ℤ) := #[#[(-10080)],#[(-10080),(-9240),(-8400),(-7560),(-6720),(-5880),(-5040)],#[(-10080),(-9240),(-8400),(-7560),(-6720),(-5880),(-5040),(-4200),(-3360),(-2520),(-1680),(-840),0],#[(-10080),(-9240),(-8400),(-7560),(-6720),(-5880),(-5040),(-4200),(-3360),(-2520),(-1680),(-840),0,840,3360,7560,13440,21000,30240],#[25200,15960,8400,2520,(-1680),(-4200),(-5040),(-4200),(-3360),(-2520),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960],#[96600,78960,63000,48720,36120,25200,15960,8400,2520,(-1680),(-4200),(-5040),(-4200),(-3360),(-2520),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960],#[237720,210000,183960,159600,136920,115920,96600,78960,63000,48720,36120,25200,15960,8400,2520,(-1680),(-4200),(-5040),(-4200),(-3360),(-2520),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960],#[439320,401520,365400,330960,298200,267120,237720,210000,183960,159600,136920,115920,96600,78960,63000,48720,36120,25200,15960,8400,2520,(-1680),(-4200),(-5040),(-4200),(-3360),(-2520),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960],G7R.r11,G7R.r7,G7R.r5,G7R.r2,G7R.r1]
def a4v1 : Market := ⟨4,true,fun i u => ((a4v1Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v0Fees : Array (Array ℤ) := #[#[0,(-1461),219,(-1241),829,(-326),40870],#[0,0,0,0,0,0,0],#[0,1680,915,2595,1135,2815,1354],#[0,0,0,0,0,0,0],#[0,(-1461),219,(-1241),829,(-326),40870],#[0,0,0,0,0,0,0],#[0,3074,915,2595,1135,2815,1354],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v0Reserve : Array (Array ℤ) := #[#[1466],#[1467,2927,1247,2708,1028,1793,113],#[9102,4062,2382,3147,1467,2927,1247,2708,1028,1793,113,1573,(-107)],#[108548,83348,61508,43028,27908,16148,7748,2708,1028,1793,113,1573,(-107),1354,(-326),439,(-1241),219,(-1461)],#[326144,284144,242948,204308,169028,137108,108548,83348,61508,43028,27908,16148,7748,2708,1028,1793,113,1573,(-107),1354,(-326),439,(-1241),219,(-1461)],#[607834,545674,486874,431434,379354,330634,285274,243274,204634,169354,137434,108874,83674,61834,43354,28234,16474,8074,3034,1354,2815,1135,2595,915,1680,0,1680,6720,15120,26880,42000],#[673354,607834,545674,486874,431434,379354,330634,285274,243274,204634,169354,137434,108874,83674,61834,43354,28234,16474,8074,3034,1354,2815,1135,2595,915,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000],G7R.r4,G7R.r10,G7R.r3]
def a5v0 : Market := ⟨5,false,fun i u => ((a5v0Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v1Fees : Array (Array ℤ) := #[#[0,(-400),1165,(-731),1165,(-256),40005],#[0,0,0,0,0,0,0],#[0,1680,475,2155,949,2629,1424],#[0,0,0,0,0,0,0],#[0,(-400),1165,(-731),1165,(-256),40005],#[0,0,0,0,0,0,0],#[0,1680,475,2155,949,2629,1424],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v1Reserve : Array (Array ℤ) := #[#[2116],#[2117,3322,1642,2847,1167,2373,693],#[2117,3322,1642,2847,1167,2373,693,1898,218,1424,(-256),949,(-731)],#[28048,16288,7888,2848,1168,2373,693,1898,218,1424,(-256),949,(-731),475,(-400),0,1680,6720,15120],#[137248,108688,83488,61648,43168,28048,16288,7888,2848,1168,2373,693,1898,218,1424,(-256),949,(-731),475,(-400),0,1680,6720,15120,26880],#[330704,285344,243344,204704,169424,137504,108944,83744,61904,43424,28304,16544,8144,3104,1424,2629,949,2155,475,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000],#[673424,607904,545744,486944,431504,379424,330704,285344,243344,204704,169424,137504,108944,83744,61904,43424,28304,16544,8144,3104,1424,2629,949,2155,475,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000],G7R.r4,G7R.r9,G7R.r3]
def a5v1 : Market := ⟨5,true,fun i u => ((a5v1Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g6Bonuses : Array (Array ℤ) := #[#[0,0,0,2386,0,0,0,0,14214,30991,39005,23496,0,0,0,39139,79875,105915,73155,24925,4785,28531,55805,114040,140080,107320,42509,8011,0,49521,89405,115445,82685,35307,0,0,34150,50950,59200,43456,19936,0,0,0,41321,33761,35076,0,0],G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g6Credit (i v : Cell) : ℤ := ((g6Bonuses[(i.val+1)/6-1]?.getD #[])[v.val]?).getD 0
def g6Rent : Array (Array ℤ) := #[#[0,0,0,6586,6720,0,0,0,7494,30151,42365,29376,6720,0,0,29899,76515,106755,76515,29125,8145,7531,42365,106480,136720,106480,42509,7171,0,30201,75965,106205,75965,29427,0,0,7270,29950,42400,29176,6496,0,0,0,11081,7721,11556,0,0],G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g6 : JointOffer := ⟨fun i s => ((g6Rent[(i.val+1)/6-1]?.getD #[])[s.val]?).getD 0,7560⟩
def a7v0Fees : Array (Array ℤ) := #[#[0,711,852,993,1704,1846,30442],#[0,711,852,993,1704,1846,1987],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,711,852,993,33742,1846,1987],#[0,0,0,0,0,0,0],#[0,711,852,993,1704,1846,30442]]
def a7v0Reserve : Array (Array ℤ) := #[#[3690],#[3690,2979,2838,2697,1986,1845,1704],#[3691,2980,2839,2697,1986,1845,1704,993,852,711,0,2520,10080],#[3691,2980,2839,2697,1986,1845,1704,993,852,711,0,2520,10080,22680,40320,63000,90720,123480,161280],#[44153,26513,13913,6353,3833,3691,2980,2839,2697,1986,1845,1704,993,852,711,0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[234562,191722,153922,121162,92566,64846,42166,24526,11926,4366,1846,1704,993,852,711,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],#[597442,524362,456322,393322,335362,282442,234562,191722,153922,121162,92566,64846,42166,24526,11926,4366,1846,1704,993,852,711,0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],G7R.r13]
def a7v0 : Market := ⟨7,false,fun i u => ((a7v0Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a7v1Fees : Array (Array ℤ) := #[#[0,(-624),(-742),(-892),(-1516),(-1398),27181],#[0,(-150),(-774),(-892),(-1042),(-1666),(-1784)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,57,(-774),(-892),(-1516),(-1666),(-1784)],#[0,0,0,0,0,0,0],#[0,(-624),(-742),(-892),(-1516),(-1398),27181]]
def a7v1Reserve : Array (Array ℤ) := #[#[(-3806)],#[(-3806),(-3182),(-3064),(-2914),(-2290),(-2172),(-1548)],#[(-3300),(-3182),(-3032),(-2408),(-2290),(-2140),(-1516),(-1398),(-774),(-624),0,2520,10080],#[37138,19498,6898,(-662),(-3182),(-3300),(-3182),(-3032),(-2408),(-2290),(-2140),(-1516),(-1398),(-774),(-624),0,2520,10080,22680],#[229517,186677,148877,116117,87538,59818,37138,19498,6898,(-662),(-3182),(-3300),(-3182),(-3032),(-2408),(-2290),(-2140),(-1516),(-1398),(-774),(-624),0,2520,10080,22680],#[594181,521101,453061,390061,332101,279181,231301,188461,150661,117901,89322,61602,38922,21282,8682,1122,(-1398),(-1516),(-892),(-742),(-624),0,2520,10080,22680,40320,63000,90720,123480,161280,204120],#[594181,521101,453061,390061,332101,279181,231301,188461,150661,117901,89322,61602,38922,21282,8682,1122,(-1398),(-1516),(-892),(-742),(-624),0,2520,10080,22680,40320,63000,90720,123480,161280,204120,252000,304920,362880,425880,493920,567000],G7R.r13]
def a7v1 : Market := ⟨7,true,fun i u => ((a7v1Fees[(i.val+1)/7-1]?.getD #[])[u]?).getD 0,fun j u => ((a7v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a8v0Fees : Array (Array ℤ) := #[#[0,1909,5463,5581,27938,6121,7801],#[0,1680,541,5581,7261,8941,7801],#[0,0,0,0,0,0,0],#[0,1680,541,5581,7261,8941,7801],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a8v0Reserve : Array (Array ℤ) := #[#[15602],#[15602,16742,15062,10022,8342,9481,7801],#[68281,49801,34681,22921,14521,9481,7801,8941,7261,2221,541,1680,0],#[249721,211081,175801,143881,115321,90121,68281,49801,34681,22921,14521,9481,7801,8941,7261,2221,541,1680,0],#[544320,485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480],G7R.r19,G7R.r15]
def a8v0 : Market := ⟨8,false,fun i u => ((a8v0Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a8v1Fees : Array (Array ℤ) := #[#[0,1680,3396,3835,4808,4854,4680],#[0,545,1020,2700,3174,4854,3546],#[0,0,0,0,0,0,0],#[0,545,1020,2700,3174,4854,3546],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a8v1Reserve : Array (Array ℤ) := #[#[8399],#[8400,6720,6246,4566,4091,3546,3719],#[45546,30426,18666,10266,5226,3546,4854,3174,2700,1020,545,0,1680],#[206826,171546,139626,111066,85866,64026,45546,30426,18666,10266,5226,3546,4854,3174,2700,1020,545,0,1680],#[485520,430080,378000,329280,283920,241920,203280,168000,136080,107520,82320,60480,42000,26880,15120,6720,1680,0,1680,6720,15120,26880,42000,60480,82320],G7R.r19,G7R.r15]
def a8v1 : Market := ⟨8,true,fun i u => ((a8v1Fees[(i.val+1)/8-1]?.getD #[])[u]?).getD 0,fun j u => ((a8v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g9Bonuses : Array (Array ℤ) := #[G7R.r18,G7R.r0,G7R.r18,G7R.r0,G7R.r0]
def g9Credit (i v : Cell) : ℤ := ((g9Bonuses[(i.val+1)/9-1]?.getD #[])[v.val]?).getD 0
def g9Rent : Array (Array ℤ) := #[G7R.r16,G7R.r0,G7R.r16,G7R.r0,G7R.r0]
def g9 : JointOffer := ⟨fun i s => ((g9Rent[(i.val+1)/9-1]?.getD #[])[s.val]?).getD 0,42231⟩
def g10Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g10Credit (i v : Cell) : ℤ := ((g10Bonuses[(i.val+1)/10-1]?.getD #[])[v.val]?).getD 0
def g10Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g10 : JointOffer := ⟨fun i s => ((g10Rent[(i.val+1)/10-1]?.getD #[])[s.val]?).getD 0,1680⟩
def g11Bonuses : Array (Array ℤ) := #[#[0,0,0,26946,43879,0,0,0,13463,0,0,0,13463,0,0,23,10520,36945,11294,23,46504,28165,0,36395,69320,36755,504,28165,0,1100,10744,35811,11518,1099,0,0,14563,1123,0,0,14563,0,0,0,45529,28596,45655,0,0],G7R.r0,#[0,0,0,0,1123,0,0,0,1099,19580,31579,19580,1100,0,0,19304,70121,100169,70896,19305,2525,504,31139,99454,140745,99310,31139,0,0,18755,68696,98485,69470,18755,0,0,0,18480,30480,18480,0,0,0,0,3811,0,0,0,0],G7R.r0]
def g11Credit (i v : Cell) : ℤ := ((g11Bonuses[(i.val+1)/11-1]?.getD #[])[v.val]?).getD 0
def g11Rent : Array (Array ℤ) := #[#[0,0,0,30781,44354,0,0,0,18523,860,(-365),86,17749,0,0,883,7180,23980,7180,109,46329,32550,185,23980,40780,23980,329,32190,0,1736,7180,23980,7180,961,0,0,19399,1759,769,985,18625,0,0,0,50365,33565,50840,0,0],G7R.r0,#[0,0,0,216,349,0,0,0,1123,23780,35995,23006,349,0,0,23528,70145,100385,70145,22754,1774,1160,35995,100110,130350,100110,36139,800,0,23831,69595,99835,69595,23057,0,0,899,23579,36030,22805,125,0,0,0,4710,1350,5185,0,0],G7R.r0]
def g11 : JointOffer := ⟨fun i s => ((g11Rent[(i.val+1)/11-1]?.getD #[])[s.val]?).getD 0,5185⟩
def g12Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g12Credit (i v : Cell) : ℤ := ((g12Bonuses[(i.val+1)/12-1]?.getD #[])[v.val]?).getD 0
def g12Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g12 : JointOffer := ⟨fun i s => ((g12Rent[(i.val+1)/12-1]?.getD #[])[s.val]?).getD 0,1680⟩
def a13v0Fees : Array (Array ℤ) := #[#[0,2115,5975,5256,5975,3250,44446],#[0,(-460),7100,5256,7952,416,2785],#[0,1819,6514,3860,19486,1595,1135]]
def a13v0Reserve : Array (Array ℤ) := #[#[6391],#[6391,4276,675,1135,416,3400,3860],#[46495,21295,6175,1135,1595,6635,3860,6514,1819,0,5040,20160,45360],G7R.r21]
def a13v0 : Market := ⟨13,false,fun i u => ((a13v0Fees[(i.val+1)/13-1]?.getD #[])[u]?).getD 0,fun j u => ((a13v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a13v1Fees : Array (Array ℤ) := #[#[0,325,3240,2916,3240,469,40730],#[0,90,7626,3487,6852,(-684),(-360)],#[0,325,4997,2916,4730,(-450),(-360)]]
def a13v1Reserve : Array (Array ℤ) := #[#[2556],#[2556,2232,(-270),(-360),(-684),3006,2916],#[45000,19800,4680,(-360),(-450),4590,2916,4997,325,0,5040,20160,45360],G7R.r21]
def a13v1 : Market := ⟨13,true,fun i u => ((a13v1Fees[(i.val+1)/13-1]?.getD #[])[u]?).getD 0,fun j u => ((a13v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g14Bonuses : Array (Array ℤ) := #[#[0,0,0,2237,0,0,0,0,29686,60527,75380,60020,30428,0,0,84985,139786,172663,140053,85727,52265,77721,125305,197604,230482,197872,126965,79145,0,135385,189333,222211,189601,136127,0,0,130227,161092,176180,160585,130969,0,0,0,154956,154234,155699,0,0],G7R.r0,G7R.r0]
def g14Credit (i v : Cell) : ℤ := ((g14Bonuses[(i.val+1)/14-1]?.getD #[])[v.val]?).getD 0
def g14Rent : Array (Array ℤ) := #[#[0,0,0,4757,0,0,0,0,9526,47927,65300,47420,10268,0,0,47185,109546,144943,109813,47927,1865,4641,64825,144684,180082,144952,66485,6065,0,47185,108693,144091,108961,47927,0,0,9267,47692,65300,47185,10009,0,0,0,3756,5554,4499,0,0],G7R.r0,G7R.r0]
def g14 : JointOffer := ⟨fun i s => ((g14Rent[(i.val+1)/14-1]?.getD #[])[s.val]?).getD 0,12600⟩
def g15Bonuses : Array (Array ℤ) := #[#[0,0,0,161499,157799,0,0,0,139362,178344,193919,177095,137639,0,0,150772,213713,247313,213239,149048,104073,81363,139718,220158,253758,219684,138913,79580,0,97094,159184,192784,158709,95371,0,0,30483,69488,85299,68240,28760,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0]
def g15Credit (i v : Cell) : ℤ := ((g15Bonuses[(i.val+1)/15-1]?.getD #[])[v.val]?).getD 0
def g15Rent : Array (Array ℤ) := #[#[0,0,0,164859,157799,0,0,0,172962,222024,240959,220775,171239,0,0,221332,294353,331313,293879,219608,157833,165363,240518,331038,367998,330564,239713,163580,0,221414,293584,330544,293109,219691,0,0,171603,220688,239859,219440,169880,0,0,0,161280,164640,161280,0,0],G7R.r0,G7R.r0]
def g15 : JointOffer := ⟨fun i s => ((g15Rent[(i.val+1)/15-1]?.getD #[])[s.val]?).getD 0,168000⟩
def g16Bonuses : Array (Array ℤ) := #[G7R.r17,G7R.r17,G7R.r0]
def g16Credit (i v : Cell) : ℤ := ((g16Bonuses[(i.val+1)/16-1]?.getD #[])[v.val]?).getD 0
def g16Rent : Array (Array ℤ) := #[G7R.r14,G7R.r14,G7R.r0]
def g16 : JointOffer := ⟨fun i s => ((g16Rent[(i.val+1)/16-1]?.getD #[])[s.val]?).getD 0,113518⟩
def g17Bonuses : Array (Array ℤ) := #[#[0,0,0,49061,67788,0,0,0,25224,0,1920,0,25223,0,0,1,2937,22905,3711,0,69740,49455,1809,22244,55370,22320,2029,49455,0,0,2061,21770,2835,1,0,0,25223,0,1920,0,25224,0,0,0,72126,46020,59935,0,0],#[0,0,0,6186,17388,0,0,0,4201,0,1920,0,4200,0,0,1,22595,52835,22595,0,19340,7514,2029,52704,83075,52560,2029,7010,0,0,22595,52010,22595,1,0,0,4200,0,1920,0,4200,0,0,0,21726,5700,9535,0,0]]
def g17Credit (i v : Cell) : ℤ := ((g17Bonuses[(i.val+1)/17-1]?.getD #[])[v.val]?).getD 0
def g17Rent : Array (Array ℤ) := #[#[0,0,0,50081,67014,0,0,0,34464,6720,2135,5946,33689,0,0,6744,2960,16400,2960,5969,68989,51850,2685,16400,29840,16400,2829,51490,0,7596,2960,16400,2960,6822,0,0,35339,7619,3270,6845,34565,0,0,0,73025,52865,73500,0,0],#[0,0,0,9761,16614,0,0,0,4224,6720,12215,5946,3449,0,0,6744,33200,56720,33200,5969,18589,11530,12765,56720,80240,56720,12909,11170,0,7596,33200,56720,33200,6822,0,0,5099,7619,13350,6845,4325,0,0,0,22625,12545,23100,0,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,13565⟩
def g18Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g18Credit (i v : Cell) : ℤ := ((g18Bonuses[(i.val+1)/18-1]?.getD #[])[v.val]?).getD 0
def g18Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,2520⟩
def g19Bonuses : Array (Array ℤ) := #[#[0,0,0,35621,58435,0,0,0,15144,0,3635,0,15144,0,0,1,8817,31520,9591,1,59394,36015,2810,30644,68421,31419,3314,36016,0,0,7941,30621,8715,1,0,0,15143,0,1986,0,15144,0,0,0,59275,35622,50695,0,0],#[0,0,0,1986,9828,0,0,0,1,0,5280,0,0,0,0,1,32675,62385,32675,0,11780,3314,5389,61944,98195,61800,5389,2810,0,1,32675,61250,32675,1,0,0,0,0,5280,0,0,0,0,0,14166,0,1315,0,0]]
def g19Credit (i v : Cell) : ℤ := ((g19Bonuses[(i.val+1)/19-1]?.getD #[])[v.val]?).getD 0
def g19Rent : Array (Array ℤ) := #[#[0,0,0,43181,58435,0,0,0,29244,6540,3635,5766,28470,0,0,6564,7820,22940,7820,5790,60409,44950,4185,22940,38060,22940,4329,44591,0,7416,7820,22940,7820,6642,0,0,30119,7439,4770,6665,29345,0,0,0,64446,45966,64920,0,0],#[0,0,0,3881,9054,0,0,0,24,7560,14735,6786,(-751),0,0,7584,39080,64280,39080,6809,11029,5650,15285,64280,89480,64280,15429,5290,0,8436,39080,64280,39080,7662,0,0,899,8459,15870,7685,125,0,0,0,15065,6665,15540,0,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,14225⟩
def g20Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g20Credit (i v : Cell) : ℤ := ((g20Bonuses[(i.val+1)/20-1]?.getD #[])[v.val]?).getD 0
def g20Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g20 : JointOffer := ⟨fun i s => ((g20Rent[(i.val+1)/20-1]?.getD #[])[s.val]?).getD 0,0⟩
def g21Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g21Credit (i v : Cell) : ℤ := ((g21Bonuses[(i.val+1)/21-1]?.getD #[])[v.val]?).getD 0
def g21Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g21 : JointOffer := ⟨fun i s => ((g21Rent[(i.val+1)/21-1]?.getD #[])[s.val]?).getD 0,5040⟩
def g22Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g22Credit (i v : Cell) : ℤ := ((g22Bonuses[(i.val+1)/22-1]?.getD #[])[v.val]?).getD 0
def g22Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,0⟩
def g23Bonuses : Array (Array ℤ) := #[#[0,0,0,17141,34074,0,0,0,3383,0,3635,0,3383,0,0,23,20600,56720,21374,23,39234,17535,2810,55844,102021,56619,3314,17535,0,0,19724,55821,20499,0,0,0,3383,23,1985,0,3384,0,0,0,34074,17141,32215,0,0],#[0,0,0,1985,3108,0,0,0,0,8400,20399,8400,0,0,0,8400,59216,89264,59991,8400,5060,3314,20509,88824,136835,88680,20509,2810,0,8400,58341,88130,59115,8400,0,0,0,8400,20400,8400,0,0,0,0,7446,3635,0,0,0]]
def g23Credit (i v : Cell) : ℤ := ((g23Bonuses[(i.val+1)/23-1]?.getD #[])[v.val]?).getD 0
def g23Rent : Array (Array ℤ) := #[#[0,0,0,22656,34549,0,0,0,12078,(-545),(-90),(-1319),11304,0,0,(-522),10815,29295,10815,(-1296),36524,24425,460,29295,47775,29295,604,24065,0,331,10815,29295,10815,(-444),0,0,12954,354,1044,(-420),12180,0,0,0,40560,25440,41035,0,0],#[0,0,0,521,2334,0,0,0,24,17640,28175,16866,(-751),0,0,17664,59240,87800,59240,16889,4309,2290,28725,87800,116360,87800,28869,1930,0,18516,59240,87800,59240,17742,0,0,899,18539,29310,17765,125,0,0,0,8345,3305,8820,0,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,8820⟩
def g24Bonuses : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g24Credit (i v : Cell) : ℤ := ((g24Bonuses[(i.val+1)/24-1]?.getD #[])[v.val]?).getD 0
def g24Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,some a5v0,some a5v1,none,none,some a7v0,some a7v1,some a8v0,some a8v1,none,none,none,none,none,none,none,none,some a13v0,some a13v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,none,some g6,none,none,some g9,some g10,some g11,some g12,none,some g14,some g15,some g16,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def allDonorRows : Array (Array ℕ) := #[#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],#[1,1,1,6,1,1,1,1,6,6,6,6,1,1,1,6,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,1,1,6,6,6,6,6,1,1,1,6,6,6,1,1],#[1,1,1,9,9,1,1,1,9,9,9,9,1,1,1,9,9,9,9,9,9,9,9,9,9,9,9,1,1,9,9,9,9,9,1,1,1,9,9,9,1,1,1,1,9,1,9,1,1],#[1,1,1,11,11,1,1,1,11,1,1,1,11,1,1,11,11,11,11,11,11,11,1,11,11,11,11,11,1,11,11,11,11,11,1,1,11,11,1,1,11,1,1,1,11,11,11,1,1],#[1,1,1,14,1,1,1,1,14,14,14,14,14,1,1,14,14,14,14,14,14,14,14,14,14,14,14,14,1,14,14,14,14,14,1,1,14,14,14,14,14,1,1,1,14,14,14,1,1],#[1,1,1,15,15,1,1,1,15,15,15,15,15,1,1,15,15,15,15,15,15,15,15,15,15,15,15,15,1,15,15,15,15,15,1,1,15,15,15,15,15,1,1,1,1,1,1,1,1],#[1,1,1,16,16,1,1,1,16,16,16,16,16,1,1,16,16,16,16,16,1,16,16,16,16,16,16,16,1,16,16,16,16,16,1,1,16,16,16,16,16,1,1,1,1,16,1,1,1],#[1,1,1,17,17,1,1,1,17,1,17,1,17,1,1,17,17,17,17,1,17,17,17,17,17,17,17,17,1,1,17,17,17,17,1,1,17,1,17,1,17,1,1,1,17,17,17,1,1],#[1,1,1,19,19,1,1,1,19,1,19,1,19,1,1,19,19,19,19,19,19,19,19,19,19,19,19,19,1,1,19,19,19,19,1,1,19,1,19,1,19,1,1,1,19,19,19,1,1],#[1,1,1,23,23,1,1,1,23,1,23,1,23,1,1,23,23,23,23,23,23,23,23,23,23,23,23,23,1,1,23,23,23,1,1,1,23,23,23,1,23,1,1,1,23,23,23,1,1],#[1,1,1,1,11,1,1,1,11,11,11,11,11,1,1,11,11,11,11,11,11,11,11,11,11,11,11,1,1,11,11,11,11,11,1,1,1,11,11,11,1,1,1,1,11,1,1,1,1],#[1,1,1,19,19,1,1,1,19,1,19,1,1,1,1,19,19,19,19,1,19,19,19,19,19,19,19,19,1,19,19,19,19,19,1,1,1,1,19,1,1,1,1,1,19,1,19,1,1],#[1,1,1,23,23,1,1,1,1,23,23,23,1,1,1,23,23,23,23,23,23,23,23,23,23,23,23,23,1,23,23,23,23,23,1,1,1,23,23,23,1,1,1,1,23,23,1,1,1]]
def donorRows : Array ℕ := #[0,0,0,0,0,1,0,0,2,0,3,0,0,4,5,6,7,0,8,0,0,0,9,0,0,0,2,0,0,0,0,6,10,7,0,0,0,11,0,0,0,0,0,0,0,12,0,0,0]
def donor (i v : Cell) : ℕ := ((allDonorRows[donorRows[i.val]?.getD 0]?.getD #[])[v.val]?).getD 1
def groupCredits : Array (Cell → Cell → ℤ) := #[fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,g6Credit,fun _ _ => 0,fun _ _ => 0,g9Credit,g10Credit,g11Credit,g12Credit,fun _ _ => 0,g14Credit,g15Credit,g16Credit,g17Credit,g18Credit,g19Credit,g20Credit,g21Credit,g22Credit,g23Credit,g24Credit]
def credit (d : ℕ) (i v : Cell) : ℤ := ((groupCredits[d]?).getD (fun _ _ => 0)) i v
def postedRow : Cell → ℤ := fun i => (#[383860,404020,411015,438060,416094,520581,428184,516135,497516,525000,424640,879610,423316,564044,756609,664638,413700,890805,421921,900900,801795,558600,431635,1520385,416094,472947,497516,857220,383860,1075070,383860,664638,514210,464100,539319,1533855,383860,473340,501791,1031940,383860,1550625,383860,659400,933110,500220,383860,1700175,428184] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,0,(-6218),(-57439),(-6486),0,0,0,(-107076),(-236880),(-275485),(-237654),(-107851),0,0,(-236856),(-342700),(-363280),(-342700),(-237630),(-4511),(-55670),(-274935),(-363280),(-383860),(-363280),(-274791),(-56029),0,(-236004),(-342700),(-363280),(-342700),(-236778),0,0,(-106201),(-235980),(-274350),(-236754),(-106975),0,0,0,(-475),(-54654),0,0,0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace DelacorteSevenWinningForwardFirstCaseSecond
abbrev CurrentH2 : Prop := OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2
theorem receiver (every : ∀q:Equiv.Perm Cell,q 47=0 → q 23=48 → q 35=6 → q 41=42 → q 11=35 → q 17=43 → q 44=7 → q 19=47 → q 29=13 → q 39=1 → q 20=5 → q 43=14 → q 21=34 → q 27=41 → q 9=28 → trueScore q≤57192) : CurrentH2 := by
 intro g inj a48 a24 a36 a42 a12 a18 a45 a20 a30 a40 a21 a44 a22 a28 a10
 let idx:=SevenOneOriginalBoard.idx
 let q:Equiv.Perm Cell:=Equiv.ofBijective (fun i=>idx (g i))
   ⟨fun _ _ h=>inj (SevenOneOriginalBoard.idxSep _ _ h),
    (Finite.injective_iff_surjective_of_equiv (Equiv.refl Cell)).mp (fun _ _ h=>inj (SevenOneOriginalBoard.idxSep _ _ h))⟩
 have coords (i:Cell):q i=idx (g i):=rfl
 have p48:q 47=0:=by rw [coords,a48];rfl
 have p24:q 23=48:=by rw [coords,a24];rfl
 have p36:q 35=6:=by rw [coords,a36];rfl
 have p42:q 41=42:=by rw [coords,a42];rfl
 have p12:q 11=35:=by rw [coords,a12];rfl
 have p18:q 17=43:=by rw [coords,a18];rfl
 have p45:q 44=7:=by rw [coords,a45];rfl
 have p20:q 19=47:=by rw [coords,a20];rfl
 have p30:q 29=13:=by rw [coords,a30];rfl
 have p40:q 39=1:=by rw [coords,a40];rfl
 have p21:q 20=5:=by rw [coords,a21];rfl
 have p44:q 43=14:=by rw [coords,a44];rfl
 have p22:q 21=34:=by rw [coords,a22];rfl
 have p28:q 27=41:=by rw [coords,a28];rfl
 have p10:q 9=28:=by rw [coords,a10];rfl
 have solved:=every q p48 p24 p36 p42 p12 p18 p45 p20 p30 p40 p21 p44 p22 p28 p10
 change SevenMixedOriginalObjective.registered g≤4*(57192:ℤ)
 have eq:SevenMixedOriginalObjective.registered g=4*trueScore q:=SevenOneOriginalBoard.scale g
 omega
def freeSeats : List Cell := [2,3,4,8,9,10,11,12,15,16,17,18,19,20,21,22,23,24,25,26,27,29,30,31,32,33,36,37,38,39,40,44,45,46]
def expected (i:Cell) : List Cell := if i=47 then [0] else if i=23 then [48] else if i=35 then [6] else if i=41 then [42] else if i=11 then [35] else if i=17 then [43] else if i=44 then [7] else if i=19 then [47] else if i=29 then [13] else if i=39 then [1] else if i=20 then [5] else if i=43 then [14] else if i=21 then [34] else if i=27 then [41] else if i=9 then [28] else freeSeats
theorem firstExactly : ∀i,GridPrices.ActualWinningForwardSubbranchTwoOriginalPrices2First.allowed i=expected i:=by decide +kernel
theorem enter (q:Equiv.Perm Cell) (p47:q 47=0) (p23:q 23=48) (p35:q 35=6) (p41:q 41=42) (p11:q 11=35) (p17:q 17=43) (p44:q 44=7) (p19:q 19=47) (p29:q 29=13) (p39:q 39=1) (p20:q 20=5) (p43:q 43=14) (p21:q 21=34) (p27:q 27=41) (p9:q 9=28) : ∀i,q i∈GridPrices.ActualWinningForwardSubbranchTwoOriginalPrices2First.allowed i:=by
 intro i
 rw [firstExactly]
 unfold expected
 by_cases e47:i=47
 · subst i;change q 47∈([0]:List Cell);exact List.mem_singleton.mpr p47
 simp only [if_neg e47]
 by_cases e23:i=23
 · subst i;change q 23∈([48]:List Cell);exact List.mem_singleton.mpr p23
 simp only [if_neg e23]
 by_cases e35:i=35
 · subst i;change q 35∈([6]:List Cell);exact List.mem_singleton.mpr p35
 simp only [if_neg e35]
 by_cases e41:i=41
 · subst i;change q 41∈([42]:List Cell);exact List.mem_singleton.mpr p41
 simp only [if_neg e41]
 by_cases e11:i=11
 · subst i;change q 11∈([35]:List Cell);exact List.mem_singleton.mpr p11
 simp only [if_neg e11]
 by_cases e17:i=17
 · subst i;change q 17∈([43]:List Cell);exact List.mem_singleton.mpr p17
 simp only [if_neg e17]
 by_cases e44:i=44
 · subst i;change q 44∈([7]:List Cell);exact List.mem_singleton.mpr p44
 simp only [if_neg e44]
 by_cases e19:i=19
 · subst i;change q 19∈([47]:List Cell);exact List.mem_singleton.mpr p19
 simp only [if_neg e19]
 by_cases e29:i=29
 · subst i;change q 29∈([13]:List Cell);exact List.mem_singleton.mpr p29
 simp only [if_neg e29]
 by_cases e39:i=39
 · subst i;change q 39∈([1]:List Cell);exact List.mem_singleton.mpr p39
 simp only [if_neg e39]
 by_cases e20:i=20
 · subst i;change q 20∈([5]:List Cell);exact List.mem_singleton.mpr p20
 simp only [if_neg e20]
 by_cases e43:i=43
 · subst i;change q 43∈([14]:List Cell);exact List.mem_singleton.mpr p43
 simp only [if_neg e43]
 by_cases e21:i=21
 · subst i;change q 21∈([34]:List Cell);exact List.mem_singleton.mpr p21
 simp only [if_neg e21]
 by_cases e27:i=27
 · subst i;change q 27∈([41]:List Cell);exact List.mem_singleton.mpr p27
 simp only [if_neg e27]
 by_cases e9:i=9
 · subst i;change q 9∈([28]:List Cell);exact List.mem_singleton.mpr p9
 simp only [if_neg e9]
 have vacant:q i∉([0,48,6,42,35,43,7,47,13,1,5,14,34,41,28]:List Cell):=by
  intro hit
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with h47|h23|h35|h41|h11|h17|h44|h19|h29|h39|h20|h43|h21|h27|h9
  · exact e47 (q.injective (h47.trans p47.symm))
  · exact e23 (q.injective (h23.trans p23.symm))
  · exact e35 (q.injective (h35.trans p35.symm))
  · exact e41 (q.injective (h41.trans p41.symm))
  · exact e11 (q.injective (h11.trans p11.symm))
  · exact e17 (q.injective (h17.trans p17.symm))
  · exact e44 (q.injective (h44.trans p44.symm))
  · exact e19 (q.injective (h19.trans p19.symm))
  · exact e29 (q.injective (h29.trans p29.symm))
  · exact e39 (q.injective (h39.trans p39.symm))
  · exact e20 (q.injective (h20.trans p20.symm))
  · exact e43 (q.injective (h43.trans p43.symm))
  · exact e21 (q.injective (h21.trans p21.symm))
  · exact e27 (q.injective (h27.trans p27.symm))
  · exact e9 (q.injective (h9.trans p9.symm))
 have allFree : ∀s:Cell,s∉([0,48,6,42,35,43,7,47,13,1,5,14,34,41,28]:List Cell) → s∈freeSeats:=by decide +kernel
 exact allFree (q i) vacant
end DelacorteSevenWinningForwardFirstCaseSecond

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
def permittedChairs : Array (List Cell) := #[[16,17,18,23,24,25,30,31,32],[16,18,30,32],[10,11,15,16,18,19,22,26,30,32,33,37,38,39],[9,10,11,15,19,22,26,27,29,33,37,38,39,45],[9,10,11,15,16,18,19,22,26,27,29,30,32,33,37,38,39,45],[3,4,12],[2,3,4,8,12,20,21,27,29,33,36,40,44,45,46],[12,27,36,40,45],[28],[9,10,11,15,19,22,26,29,33,37,38,39],[35],[2,3,4],[44,45,46],[20,27,44,45,46],[9,10,11,15,16,18,19,22,26,29,30,32,33,37,38,39],[43],[47],[5],[34],[8,9,10,11,12,15,19,22,26,29,33,36,37,38,39,40],[48],[2,3,4,8,9,11,12,15,19,20,21,27,29,33,36,37,39,40,44,45],[41],[13],[2,3,4,8,12,20,21,27,36,40,44,45,46],[6],[3,8,9,11,12,15,19,21,27,29,33,36,37,39,40,45,46],[1],[42],[14],[7],[2,3,4,8,12,21,27,36,40,45,46],[0]]
def seatRow : Array ℕ := #[0,1,2,3,4,5,3,6,7,8,9,10,4,11,12,13,14,15,9,16,17,18,19,20,4,21,7,22,0,23,0,13,24,19,6,25,0,26,6,27,0,28,0,29,30,31,0,32,3]
def allowed : Seats := fun i => (permittedChairs[seatRow[i.val]?.getD 0]?).getD []
def projectedRows : Array (List ℕ) := #[[2,3,4],[2,4],[1,2,3,4,5],[1,2,3,4,5,6],[0,1],[0,1,2,3,4,5,6],[1,3,5,6],[4],[5],[0],[6],[2,3,6],[1],[0,1,2,3,5,6],[2],[0,1,3,5,6],[3,4,5],[2,3,4,6]]
def viewRow : Array ℕ := #[0,1,2,3,3,4,3,5,6,7,2,8,3,9,10,11,2,10,2,10,9,7,2,10,3,5,6,8,0,12,0,11,13,2,5,9,0,5,5,9,0,10,0,14,12,15,0,9,3,0,1,2,3,3,16,3,5,6,9,2,9,3,0,0,17,2,12,2,8,8,10,2,10,3,5,6,10,0,10,0,17,5,2,5,10,0,5,5,12,0,9,0,9,9,5,0,9,3]
def proj : ProjectionMenu := fun a i => (projectedRows[viewRow[(if a then 49 else 0)+i.val]?.getD 0]?).getD []
theorem projects (a : Bool) (i s : Cell) (v : s∈allowed i) : component a s∈proj a i := by
  have t : ∀ a i,(allowed i).all (fun s => decide (component a s∈proj a i))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (t a i) s v)
def a2v0 : Market := ⟨2,false,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a2v1 : Market := ⟨2,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a3v0 : Market := ⟨3,false,fun _ u => 382*((u:ℤ)-3),fun k u => 0+(-382)*((u:ℤ)-3*(k:ℤ))⟩
def a3v1 : Market := ⟨3,true,fun _ u => 0*((u:ℤ)-3),fun k u => 0+0*((u:ℤ)-3*(k:ℤ))⟩
def a4v0Fees : Array (Array ℤ) := #[#[0,0,(-840),0,0,(-153),20771],#[0,(-2520),(-3360),(-4200),(-5040),(-7560),(-8400)],#[0,0,0,0,0,0,0],#[0,0,0,(-840),0,0,(-5040)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,(-840),0,0,(-5040)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a4v0Reserve : Array (Array ℤ) := #[#[(-9240)],#[(-11760),(-9240),(-8400),(-7560),(-6720),(-4200),(-3360)],#[(-10080),(-9240),(-6720),(-5880),(-5040),(-4200),(-1680),(-840),0,840,3360,7560,13440],#[10920,3360,(-2520),(-6720),(-9240),(-10080),(-9240),(-6720),(-5880),(-5040),(-4200),(-1680),(-840),0,840,3360,7560,13440,21000],#[96600,78960,63000,48720,36120,25200,15960,8400,2520,(-1680),(-4200),(-5040),(-4200),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040],#[237720,210000,183960,159600,136920,115920,96600,78960,63000,48720,36120,25200,15960,8400,2520,(-1680),(-4200),(-5040),(-4200),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040],#[439320,401520,365400,330960,298200,267120,237720,210000,183960,159600,136920,115920,96600,78960,63000,48720,36120,25200,15960,8400,2520,(-1680),(-4200),(-5040),(-4200),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040],#[653520,607320,562800,519960,478800,439320,401520,365400,330960,298200,267120,237720,210000,183960,159600,136920,115920,96600,78960,63000,48720,36120,25200,15960,8400,2520,(-1680),(-4200),(-5040),(-4200),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000],G7R.r12,G7R.r8,G7R.r6,G7R.r2,G7R.r1]
def a4v0 : Market := ⟨4,false,fun i u => ((a4v0Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a4v1Fees : Array (Array ℤ) := #[#[0,0,(-840),(-840),(-2520),(-2673),17258],#[0,(-840),6338,(-2520),(-3360),(-4200),(-5040)],#[0,0,0,0,0,0,0],#[0,0,0,(-840),(-1680),0,(-3360)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,(-840),(-1680),0,(-3360)],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a4v1Reserve : Array (Array ℤ) := #[#[(-5880)],#[(-6720),(-5880),(-5040),(-4200),(-3360),(-2520),(-1680)],#[(-6720),(-5880),(-5040),(-4200),(-3360),(-2520),(-1680),(-840),0,840,3360,7560,13440],#[(-6720),(-5880),(-5040),(-4200),(-3360),(-2520),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000],#[26880,17640,10080,4200,0,(-2520),(-3360),(-2520),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640],#[98280,80640,64680,50400,37800,26880,17640,10080,4200,0,(-2520),(-3360),(-2520),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000],#[239400,211680,185640,161280,138600,117600,98280,80640,64680,50400,37800,26880,17640,10080,4200,0,(-2520),(-3360),(-2520),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000],#[441000,403200,367080,332640,299880,268800,239400,211680,185640,161280,138600,117600,98280,80640,64680,50400,37800,26880,17640,10080,4200,0,(-2520),(-3360),(-2520),(-1680),(-840),0,840,3360,7560,13440,21000,30240,41160,53760,68040,84000,101640,120960,141960,164640,189000],G7R.r11,G7R.r7,G7R.r5,G7R.r2,G7R.r1]
def a4v1 : Market := ⟨4,true,fun i u => ((a4v1Fees[(i.val+1)/4-1]?.getD #[])[u]?).getD 0,fun j u => ((a4v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v0Fees : Array (Array ℤ) := #[#[0,0,1680,764,2444,1527,45971],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0],#[0,0,1680,764,2520,1527,45971],#[0,0,0,0,0,0,0],#[0,1680,764,2444,1527,3207,2291],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v0Reserve : Array (Array ℤ) := #[#[3971],#[3054,3971,2291,3207,1527,2444,764],#[10538,5498,3818,4734,3054,3971,2291,3207,1527,2444,764,1680,0],#[111338,86138,64298,45818,30698,18938,10538,5498,3818,4734,3054,3971,2291,3207,1527,2444,764,1680,0],#[332182,287738,245738,207098,171818,139898,111338,86138,64298,45818,30698,18938,10538,5498,3818,4734,3054,3971,2291,3207,1527,2444,764,1680,0],#[608771,546611,487811,432371,380291,331571,286211,244211,205571,170291,138371,109811,84611,62771,44291,29171,17411,9011,3971,2291,3207,1527,2444,764,1680,0,1680,6720,15120,26880,42000],#[674291,608771,546611,487811,432371,380291,331571,286211,244211,205571,170291,138371,109811,84611,62771,44291,29171,17411,9011,3971,2291,3207,1527,2444,764,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000],G7R.r4,G7R.r10,G7R.r3]
def a5v0 : Market := ⟨5,false,fun i u => ((a5v0Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v0Reserve[j]?.getD #[])[u]?).getD 0⟩
def a5v1Fees : Array (Array ℤ) := #[#[0,0,2749,687,2367,1375,43222],#[0,0,0,0,0,0,0],#[0,0,0,1680,5269,0,0],#[0,0,0,0,0,0,0],#[0,0,2673,687,2367,1375,43222],#[0,0,0,0,0,0,0],#[0,3589,6262,6949,5956,7636,6644],#[0,0,0,0,0,0,0],#[0,0,0,0,0,0,0]]
def a5v1Reserve : Array (Array ℤ) := #[#[9698],#[11379,9699,8019,9011,7331,8323,4735],#[11379,9699,8019,9011,7331,8323,4735,3055,1375,2367,687,1680,0],#[34899,23139,14739,9699,8019,9011,7331,8323,6643,3055,1375,2367,687,1680,0,1680,6720,15120,26880],#[144099,115539,90339,68499,50019,34899,23139,14739,9699,8019,9011,7331,8323,6643,3055,1375,2367,687,1680,0,1680,6720,15120,26880,42000],#[335924,290564,248564,209924,174644,142724,114164,88964,67124,48644,33524,21764,13364,8324,6644,7636,5956,6949,5269,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000],#[678644,613124,550964,492164,436724,384644,335924,290564,248564,209924,174644,142724,114164,88964,67124,48644,33524,21764,13364,8324,6644,7636,5956,6949,5269,1680,0,1680,6720,15120,26880,42000,60480,82320,107520,136080,168000],G7R.r4,G7R.r9,G7R.r3]
def a5v1 : Market := ⟨5,true,fun i u => ((a5v1Fees[(i.val+1)/5-1]?.getD #[])[u]?).getD 0,fun j u => ((a5v1Reserve[j]?.getD #[])[u]?).getD 0⟩
def g6Rent : Array (Array ℤ) := #[#[0,0,0,0,2520,0,0,0,0,0,0,0,2520,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g6 : JointOffer := ⟨fun i s => ((g6Rent[(i.val+1)/6-1]?.getD #[])[s.val]?).getD 0,3360⟩
def g7Rent : Array (Array ℤ) := #[G7R.r20,#[0,0,0,2520,(-687),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0,#[0,0,0,1833,(-382),0,0,0,7407,0,0,0,1680,0,0,0,0,0,0,0,0,10538,0,0,0,0,0,1527,0,38640,0,0,0,31920,0,0,7255,0,0,0,535,0,0,0,5575,4047,11149,0,0],G7R.r0,G7R.r20]
def g7 : JointOffer := ⟨fun i s => ((g7Rent[(i.val+1)/7-1]?.getD #[])[s.val]?).getD 0,2061⟩
def g8Rent : Array (Array ℤ) := #[#[0,0,0,8858,9011,0,0,0,11073,0,0,0,12753,0,0,0,0,0,0,0,15884,14738,0,0,0,0,0,17411,0,37113,0,0,0,37800,0,0,17487,0,0,0,18175,0,0,0,16265,21764,31233,0,0],G7R.r23,G7R.r0,G7R.r23,G7R.r0,G7R.r0]
def g8 : JointOffer := ⟨fun i s => ((g8Rent[(i.val+1)/8-1]?.getD #[])[s.val]?).getD 0,32454⟩
def g9Rent : Array (Array ℤ) := #[G7R.r22,G7R.r0,G7R.r22,G7R.r0,G7R.r0]
def g9 : JointOffer := ⟨fun i s => ((g9Rent[(i.val+1)/9-1]?.getD #[])[s.val]?).getD 0,9622⟩
def g10Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g10 : JointOffer := ⟨fun i s => ((g10Rent[(i.val+1)/10-1]?.getD #[])[s.val]?).getD 0,1680⟩
def g11Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-3360),(-1680),0,0,0,0,0,0,0,(-2673),0,0,(-2520),0,0,0,(-1909),0,0,840,0,0,0,(-1833),0,0,0,(-153),(-1833),(-1833),0,0,0,0,0,0,0,0,0],G7R.r0,#[0,0,0,0,(-687),0,0,0,993,0,0,0,(-687),0,0,0,0,0,0,0,382,3055,0,0,0,0,0,687,0,0,0,0,0,0,0,0,840,0,0,0,(-1833),0,0,0,5575,2215,10844,0,0],G7R.r0]
def g11 : JointOffer := ⟨fun i s => ((g11Rent[(i.val+1)/11-1]?.getD #[])[s.val]?).getD 0,2367⟩
def g12Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0,G7R.r0,G7R.r0]
def g12 : JointOffer := ⟨fun i s => ((g12Rent[(i.val+1)/12-1]?.getD #[])[s.val]?).getD 0,1680⟩
def g13Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-2520),840,0,0,0,2520,1985,0,1985,(-153),0,0,(-1680),0,0,0,(-1069),40778,0,3360,1985,0,1985,687,0,0,0,2367,(-993),687,0,0,0,0,0,43451,0,0,0],#[0,0,0,76,4429,0,0,0,(-3589),3971,0,2291,(-5269),0,0,3971,0,0,0,1298,6262,4276,0,0,0,0,0,1909,0,4811,0,0,0,2138,0,0,(-2215),3818,0,2138,(-4887),0,0,0,12982,4582,0,0,0],#[0,0,0,(-1375),(-382),0,0,0,(-2062),0,0,0,(-3742),0,0,0,0,0,0,0,687,1680,0,0,0,0,0,(-687),0,15273,0,0,0,12600,0,0,(-2215),0,0,0,(-4887),0,0,0,5880,840,11149,0,0]]
def g13 : JointOffer := ⟨fun i s => ((g13Rent[(i.val+1)/13-1]?.getD #[])[s.val]?).getD 0,(-2903)⟩
def g14Rent : Array (Array ℤ) := #[#[0,0,0,2520,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],G7R.r0,G7R.r0]
def g14 : JointOffer := ⟨fun i s => ((g14Rent[(i.val+1)/14-1]?.getD #[])[s.val]?).getD 0,12600⟩
def g15Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3360,0,0,0],G7R.r0,G7R.r0]
def g15 : JointOffer := ⟨fun i s => ((g15Rent[(i.val+1)/15-1]?.getD #[])[s.val]?).getD 0,6720⟩
def g16Rent : Array (Array ℤ) := #[G7R.r24,G7R.r24,G7R.r0]
def g16 : JointOffer := ⟨fun i s => ((g16Rent[(i.val+1)/16-1]?.getD #[])[s.val]?).getD 0,7713⟩
def g17Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-6720),(-1680),0,0,0,0,(-5575),0,(-5575),(-2673),0,0,(-5880),0,0,0,(-5269),0,0,840,(-5575),0,(-5575),(-1833),0,0,0,(-153),(-5193),(-1833),0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,6720,10080,5040,2520,0,0,6720,0,0,0,4047,0,0,10920,0,0,0,11531,0,0,7560,0,0,0,4887,0,0,5575,6567,11607,4887,2902,0,0,0,0,0,0,0,0]]
def g17 : JointOffer := ⟨fun i s => ((g17Rent[(i.val+1)/17-1]?.getD #[])[s.val]?).getD 0,4887⟩
def g18Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g18 : JointOffer := ⟨fun i s => ((g18Rent[(i.val+1)/18-1]?.getD #[])[s.val]?).getD 0,2520⟩
def g19Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,(-5040),(-1680),0,0,0,0,0,0,0,(-2673),0,0,(-4200),0,0,0,(-3589),0,0,840,0,0,0,(-1833),0,0,0,(-153),(-3513),(-1833),0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,(-1680),5880,0,4200,(-3360),0,0,5880,0,0,0,3207,0,6185,0,0,0,0,0,3818,0,6720,0,0,0,4047,0,0,(-305),5727,0,4047,(-2978),0,0,0,0,6491,20160,0,0]]
def g19 : JointOffer := ⟨fun i s => ((g19Rent[(i.val+1)/19-1]?.getD #[])[s.val]?).getD 0,4047⟩
def g20Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g20 : JointOffer := ⟨fun i s => ((g20Rent[(i.val+1)/20-1]?.getD #[])[s.val]?).getD 0,0⟩
def g21Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g21 : JointOffer := ⟨fun i s => ((g21Rent[(i.val+1)/21-1]?.getD #[])[s.val]?).getD 0,5040⟩
def g22Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g22 : JointOffer := ⟨fun i s => ((g22Rent[(i.val+1)/22-1]?.getD #[])[s.val]?).getD 0,0⟩
def g23Rent : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,(-8705),(-10385),(-10385),2215,0,0,(-8705),0,0,0,(-11378),0,0,(-9545),0,0,0,(-8935),0,0,(-7865),0,0,0,(-10538),0,0,5269,(-8858),(-8858),(-10538),2596,0,0,0,0,0,0,0,0],#[0,0,0,305,1298,0,0,0,0,0,0,0,(-1680),0,0,0,0,0,0,0,0,4505,0,0,0,0,0,2138,0,0,0,0,0,0,0,0,1375,0,0,0,(-1298),0,0,0,0,4811,15120,0,0]]
def g23 : JointOffer := ⟨fun i s => ((g23Rent[(i.val+1)/23-1]?.getD #[])[s.val]?).getD 0,(-1298)⟩
def g24Rent : Array (Array ℤ) := #[G7R.r0,G7R.r0]
def g24 : JointOffer := ⟨fun i s => ((g24Rent[(i.val+1)/24-1]?.getD #[])[s.val]?).getD 0,0⟩
def markets : Array (Option Market) := #[none,none,none,none,some a2v0,some a2v1,some a3v0,some a3v1,some a4v0,some a4v1,some a5v0,some a5v1,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
def book : Book := fun d a => (markets[2*d+(if a then 1 else 0)]?).join
def groups : Array (Option JointOffer) := #[none,none,none,none,none,none,some g6,some g7,some g8,some g9,some g10,some g11,some g12,some g13,some g14,some g15,some g16,some g17,some g18,some g19,some g20,some g21,some g22,some g23,some g24]
def joint : JointBook := fun d => (groups[d]?).join
def postedRow : Cell → ℤ := fun i => (#[391975,412135,419237,446040,427408,523396,434968,527673,487277,525000,430080,879824,424200,571735,598615,617629,413280,891126,421680,900900,801474,558600,429775,1520706,427408,476051,487277,857220,391975,1074856,391975,617629,520190,470400,552797,1533534,391975,477960,503695,1031940,391975,1550946,391975,659400,932896,506520,391975,1699854,434968] : Array ℤ)[i.val]?.getD 0
def postedChair : Cell → ℤ := fun s => (#[0,0,(-13135),(-63955),(-13822),0,0,0,(-113400),(-243180),(-283920),(-244860),(-115080),0,0,(-243180),(-350815),(-371395),(-350815),(-245853),(-11989),(-59755),(-283080),(-371395),(-391975),(-371395),(-282469),(-62122),0,(-242340),(-350815),(-371395),(-350815),(-245013),0,0,(-112025),(-243333),(-282393),(-245013),(-114698),0,0,0,(-5269),(-59449),0,0,0] : Array ℤ)[s.val]?.getD 0
def paid (d : ℕ) := compressedMixedBill 420 proj allowed book joint d
def matched (i : Cell) := (allowed i).all (fun s => decide ((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s ≤ postedRow i+postedChair s))
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
def nextRoom : ℤ := 4529
def certifiedAccount (d : ℕ) := actualPaidCredit 420 proj allowed book joint credit d
def gate (i : Cell) := (allowed i).all fun s => decide (s∈ActualWinningForwardSubbranchTwoOriginalPrices2Terminal.allowed i) || decide (donor i s∈Icc 1 24 ∧ nextRoom<claimOneCredit joint credit (donor i s) i s+postedRow i+postedChair s-((420:ℤ)*value W i.val*r s.val+mixedTotalRent book joint i s))
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem cashRemaining : (∑j,postedRow j)+(∑s,postedChair s)-mixedTotalFloor book joint-(420:ℤ)*(57192+1)=nextRoom := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount1 : certifiedAccount 1=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount2 : certifiedAccount 2=true := by
  change (compressedEntry 420 proj 2 false (book 2 false) && compressedEntry 420 proj 2 true (book 2 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 2 proj false 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 2 proj true 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount3 : certifiedAccount 3=true := by
  change (compressedEntry 420 proj 3 false (book 3 false) && compressedEntry 420 proj 3 true (book 3 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 3 proj false (-275) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 3 proj true 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount4 : certifiedAccount 4=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount5 : certifiedAccount 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount6 : certifiedAccount 6=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount7 : certifiedAccount 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount8 : certifiedAccount 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount9 : certifiedAccount 9=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount10 : certifiedAccount 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount11 : certifiedAccount 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount12 : certifiedAccount 12=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount13 : certifiedAccount 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount14 : certifiedAccount 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount15 : certifiedAccount 15=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount16 : certifiedAccount 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount17 : certifiedAccount 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount18 : certifiedAccount 18=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount19 : certifiedAccount 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount20 : certifiedAccount 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount21 : certifiedAccount 21=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount22 : certifiedAccount 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount23 : certifiedAccount 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualAccount24 : certifiedAccount 24=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded0 : matched 0=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay0 : gate 0=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded1 : matched 1=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay1 : gate 1=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded2 : matched 2=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay2 : gate 2=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded3 : matched 3=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay3 : gate 3=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded4 : matched 4=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay4 : gate 4=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded5 : matched 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay5 : gate 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded6 : matched 6=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay6 : gate 6=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded7 : matched 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay7 : gate 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded8 : matched 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay8 : gate 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded9 : matched 9=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay9 : gate 9=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded10 : matched 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay10 : gate 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded11 : matched 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay11 : gate 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded12 : matched 12=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay12 : gate 12=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded13 : matched 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay13 : gate 13=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded14 : matched 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay14 : gate 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded15 : matched 15=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay15 : gate 15=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded16 : matched 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay16 : gate 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded17 : matched 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay17 : gate 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded18 : matched 18=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay18 : gate 18=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded19 : matched 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay19 : gate 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded20 : matched 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay20 : gate 20=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded21 : matched 21=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay21 : gate 21=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded22 : matched 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay22 : gate 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded23 : matched 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay23 : gate 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded24 : matched 24=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay24 : gate 24=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded25 : matched 25=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay25 : gate 25=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded26 : matched 26=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay26 : gate 26=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded27 : matched 27=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay27 : gate 27=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded28 : matched 28=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay28 : gate 28=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded29 : matched 29=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay29 : gate 29=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded30 : matched 30=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay30 : gate 30=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded31 : matched 31=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay31 : gate 31=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded32 : matched 32=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay32 : gate 32=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded33 : matched 33=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay33 : gate 33=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded34 : matched 34=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay34 : gate 34=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded35 : matched 35=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay35 : gate 35=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded36 : matched 36=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay36 : gate 36=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded37 : matched 37=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay37 : gate 37=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded38 : matched 38=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay38 : gate 38=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded39 : matched 39=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay39 : gate 39=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded40 : matched 40=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay40 : gate 40=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded41 : matched 41=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay41 : gate 41=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded42 : matched 42=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay42 : gate 42=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded43 : matched 43=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay43 : gate 43=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded44 : matched 44=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay44 : gate 44=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded45 : matched 45=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay45 : gate 45=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded46 : matched 46=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay46 : gate 46=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded47 : matched 47=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay47 : gate 47=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem funded48 : matched 48=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem repay48 : gate 48=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2First
theorem coversEveryPhysicalBoard (q : Equiv.Perm Cell) (fit : ∀j,q j∈allowed j) (high : 57192 < trueScore q) (i : Cell) : q i∈ActualWinningForwardSubbranchTwoOriginalPrices2Terminal.allowed i := by
  apply highBoardFitsNextActualMenu 420 proj allowed ActualWinningForwardSubbranchTwoOriginalPrices2Terminal.allowed book joint credit postedRow postedChair donor 57192 nextRoom projects _ _ cashRemaining _ (by norm_num) q fit high i
  · intro d hd
    obtain ⟨l,u⟩:=Finset.mem_Icc.mp hd
    interval_cases d
    · exact actualAccount1
    · exact actualAccount2
    · exact actualAccount3
    · exact actualAccount4
    · exact actualAccount5
    · exact actualAccount6
    · exact actualAccount7
    · exact actualAccount8
    · exact actualAccount9
    · exact actualAccount10
    · exact actualAccount11
    · exact actualAccount12
    · exact actualAccount13
    · exact actualAccount14
    · exact actualAccount15
    · exact actualAccount16
    · exact actualAccount17
    · exact actualAccount18
    · exact actualAccount19
    · exact actualAccount20
    · exact actualAccount21
    · exact actualAccount22
    · exact actualAccount23
    · exact actualAccount24
  · intro j s hs
    have e : matched j=true := by
      fin_cases j
      · exact funded0
      · exact funded1
      · exact funded2
      · exact funded3
      · exact funded4
      · exact funded5
      · exact funded6
      · exact funded7
      · exact funded8
      · exact funded9
      · exact funded10
      · exact funded11
      · exact funded12
      · exact funded13
      · exact funded14
      · exact funded15
      · exact funded16
      · exact funded17
      · exact funded18
      · exact funded19
      · exact funded20
      · exact funded21
      · exact funded22
      · exact funded23
      · exact funded24
      · exact funded25
      · exact funded26
      · exact funded27
      · exact funded28
      · exact funded29
      · exact funded30
      · exact funded31
      · exact funded32
      · exact funded33
      · exact funded34
      · exact funded35
      · exact funded36
      · exact funded37
      · exact funded38
      · exact funded39
      · exact funded40
      · exact funded41
      · exact funded42
      · exact funded43
      · exact funded44
      · exact funded45
      · exact funded46
      · exact funded47
      · exact funded48
    exact of_decide_eq_true (List.all_eq_true.mp e s hs)
  · intro j s hs miss
    have e : gate j=true := by
      fin_cases j
      · exact repay0
      · exact repay1
      · exact repay2
      · exact repay3
      · exact repay4
      · exact repay5
      · exact repay6
      · exact repay7
      · exact repay8
      · exact repay9
      · exact repay10
      · exact repay11
      · exact repay12
      · exact repay13
      · exact repay14
      · exact repay15
      · exact repay16
      · exact repay17
      · exact repay18
      · exact repay19
      · exact repay20
      · exact repay21
      · exact repay22
      · exact repay23
      · exact repay24
      · exact repay25
      · exact repay26
      · exact repay27
      · exact repay28
      · exact repay29
      · exact repay30
      · exact repay31
      · exact repay32
      · exact repay33
      · exact repay34
      · exact repay35
      · exact repay36
      · exact repay37
      · exact repay38
      · exact repay39
      · exact repay40
      · exact repay41
      · exact repay42
      · exact repay43
      · exact repay44
      · exact repay45
      · exact repay46
      · exact repay47
      · exact repay48
    have hh := List.all_eq_true.mp e s hs
    simp only [decide_eq_false miss,Bool.false_or] at hh
    exact of_decide_eq_true hh
end ActualWinningForwardSubbranchTwoOriginalPrices2First
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor1 : paid 1=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor2 : paid 2=true := by
  change (compressedEntry 420 proj 2 false (book 2 false) && compressedEntry 420 proj 2 true (book 2 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 2 proj false 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 2 proj true 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor3 : paid 3=true := by
  change (compressedEntry 420 proj 3 false (book 3 false) && compressedEntry 420 proj 3 true (book 3 true))=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact straightPriceReceipt 420 3 proj false (-382) 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact straightPriceReceipt 420 3 proj true 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor4 : paid 4=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor5 : paid 5=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor6 : paid 6=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor7 : paid 7=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor8 : paid 8=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor9 : paid 9=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor10 : paid 10=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor11 : paid 11=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor12 : paid 12=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor13 : paid 13=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor14 : paid 14=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor15 : paid 15=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor16 : paid 16=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor17 : paid 17=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor18 : paid 18=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor19 : paid 19=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor20 : paid 20=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor21 : paid 21=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor22 : paid 22=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor23 : paid 23=true := by decide +kernel
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem actualDivisor24 : paid 24=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open Finset SevenNearOriginalMessages
open scoped BigOperators
namespace GridPrices
def directRent (book : Book) (joint : JointBook) (d:ℕ) (i s:Cell) : ℤ :=
  match joint d with
  | none => cellFee book d false i s+cellFee book d true i s
  | some g => if d∣i.val+1 then g.rent i s else 0
theorem directRentExact (book : Book) (joint : JointBook) (d:ℕ) (i s:Cell) :
    mixedRent book joint d i s = directRent book joint d i s := by
  cases h:joint d <;> simp [mixedRent,directRent,h,st]
def directTag (book:Book) (d:ℕ) (a:Bool) : Bool :=
  match book d a with | none => true | some g => decide (g.d=d)
theorem noPhysicalInvoice (book:Book) (joint:JointBook) (d:ℕ) (i s:Cell)
    (miss:¬d∣i.val+1) (tag:∀a,directTag book d a=true) :
    directRent book joint d i s=0 := by
  have axes (a:Bool) : cellFee book d a i s=0 := by
    cases v:book d a with
    | none => simp [cellFee,v]
    | some g =>
      have t:g.d=d := by simpa [directTag,v] using tag a
      simp [cellFee,v,quotedRent,t,miss]
  cases v:joint d <;> simp [directRent,v,axes,miss]
def physicalDivisorRows : Array (List ℕ) := #[[1],[1,2],[1,3],[1,2,4],[1,5],[1,2,3,6],[1,7],[1,2,4,8],[1,3,9],[1,2,5,10],[1,11],[1,2,3,4,6,12],[1,13],[1,2,7,14],[1,3,5,15],[1,2,4,8,16],[1,17],[1,2,3,6,9,18],[1,19],[1,2,4,5,10,20],[1,3,7,21],[1,2,11,22],[1,23],[1,2,3,4,6,8,12,24],[1,5],[1,2,13],[1,3,9],[1,2,4,7,14],[1],[1,2,3,5,6,10,15],[1],[1,2,4,8,16],[1,3,11],[1,2,17],[1,5,7],[1,2,3,4,6,9,12,18],[1],[1,2,19],[1,3,13],[1,2,4,5,8,10,20],[1],[1,2,3,6,7,14,21],[1],[1,2,4,11,22],[1,3,5,9,15],[1,2,23],[1],[1,2,3,4,6,8,12,16,24],[1,7]]
def physicalDivisors (i:Cell) : Finset ℕ := ((physicalDivisorRows[i.val]?).getD []).toFinset
theorem physicalDivisorsExact : ∀i:Cell,physicalDivisors i=(Icc 1 24).filter (fun d=>d∣i.val+1) := by decide +kernel
def actualTileInvoice (book : Book) (joint : JointBook) (i s:Cell) : ℤ :=
  ∑d∈physicalDivisors i,directRent book joint d i s
theorem actualTileInvoiceExact (book:Book) (joint:JointBook)
    (tags:∀d∈Icc 1 24,∀a,directTag book d a=true) (i s:Cell) :
    mixedTotalRent book joint i s=actualTileInvoice book joint i s := by
  unfold mixedTotalRent actualTileInvoice
  rw [physicalDivisorsExact,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  rw [directRentExact]
  by_cases h:d∣i.val+1
  · simp [h]
  · simpa only [if_neg h] using noPhysicalInvoice book joint d i s h (tags d hd)
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
def fastMatch (i:Cell) : Bool := (allowed i).all fun s => decide (
  (420:ℤ)*value W i.val*r s.val+actualTileInvoice book joint i s≤postedRow i+postedChair s)
theorem honestBookTags (d:ℕ) (hd:d∈Icc 1 24) (a:Bool) : directTag book d a=true := by
  have v : ∀n:Fin 25,∀b,directTag book n.val b=true := by decide +kernel
  exact v ⟨d,Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2⟩ a
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage0 : everyActualRow fastMatch 0=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage1 : everyActualRow fastMatch 1=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage2 : everyActualRow fastMatch 2=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage3 : everyActualRow fastMatch 3=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage4 : everyActualRow fastMatch 4=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage5 : everyActualRow fastMatch 5=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem realSeatPage6 : everyActualRow fastMatch 6=true := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
theorem allEdges : ∀ i,matched i=true := by
  have pages (j:Fin 7) : everyActualRow fastMatch j=true := by
    fin_cases j
    · exact realSeatPage0
    · exact realSeatPage1
    · exact realSeatPage2
    · exact realSeatPage3
    · exact realSeatPage4
    · exact realSeatPage5
    · exact realSeatPage6
  intro i
  apply List.all_eq_true.mpr
  intro s hs
  have hh:=List.all_eq_true.mp (coveredBySevenActualRows fastMatch pages i) s hs
  have fact:=of_decide_eq_true hh
  apply decide_eq_true
  simpa only [actualTileInvoiceExact book joint honestBookTags i s] using fact
set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
theorem income : (∑ i,postedRow i)+(∑ s,postedChair s)-mixedTotalFloor book joint < (420:ℤ)*(57192+1) := by decide +kernel
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace GridPrices
namespace ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
theorem capOnEveryMatchingGrid (q : Equiv.Perm Cell) (fit : ∀ i,q i∈allowed i): trueScore q ≤ 57192 := by
  apply mixedBoardUpper 420 allowed book joint postedRow postedChair 57192 _ _ income (by norm_num) q fit
  · intro d hd
    apply compactMixedSound 420 proj allowed book joint d projects
    have bounds:=Finset.mem_Icc.mp hd
    obtain ⟨lo,hi⟩:=bounds
    interval_cases d
    · exact actualDivisor1
    · exact actualDivisor2
    · exact actualDivisor3
    · exact actualDivisor4
    · exact actualDivisor5
    · exact actualDivisor6
    · exact actualDivisor7
    · exact actualDivisor8
    · exact actualDivisor9
    · exact actualDivisor10
    · exact actualDivisor11
    · exact actualDivisor12
    · exact actualDivisor13
    · exact actualDivisor14
    · exact actualDivisor15
    · exact actualDivisor16
    · exact actualDivisor17
    · exact actualDivisor18
    · exact actualDivisor19
    · exact actualDivisor20
    · exact actualDivisor21
    · exact actualDivisor22
    · exact actualDivisor23
    · exact actualDivisor24
  · intro i s hs
    exact of_decide_eq_true (List.all_eq_true.mp (allEdges i) s hs)
end ActualWinningForwardSubbranchTwoOriginalPrices2Terminal
end GridPrices

open scoped BigOperators
open Finset SevenNearOriginalMessages
namespace DelacorteSevenWinningForwardFirstCaseSecond
theorem finish : CurrentH2 := by
 apply receiver
 intro q h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h43 h21 h27 h9
 by_contra ng
 have high:57192 < trueScore q:=lt_of_not_ge ng
 have e0:=enter q h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h43 h21 h27 h9
 have e1:∀i,q i∈GridPrices.ActualWinningForwardSubbranchTwoOriginalPrices2Terminal.allowed i:=GridPrices.ActualWinningForwardSubbranchTwoOriginalPrices2First.coversEveryPhysicalBoard q e0 high
 exact (not_le_of_gt high) (GridPrices.ActualWinningForwardSubbranchTwoOriginalPrices2Terminal.capOnEveryMatchingGrid q e1)
end DelacorteSevenWinningForwardFirstCaseSecond

theorem omaChildProof1 : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := DelacorteSevenWinningForwardFirstCaseSecond.finish

end

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 :=
  OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.main _root_.omaChildProof0 _root_.omaChildProof1
