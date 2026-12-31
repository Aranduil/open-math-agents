import OMAStatements.S_oeis_a251621
import Mathlib
-- ID: oeis-a251621
-- UTC: 2026-12-21T12:05:30Z
-- SHA: 93e1f9e9ad62a204223b2d696c83ba05ac16918c
-- Model: GPT-6

open OMA.S_oeis_a251621
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 10000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a251621.main) := by
  let L : List ℕ := [88,129,82,43,41,86,123,80,117,76,111,70,37,105,74,175,72,161,66,133,60,119,54,77,68,99,64,93,58,31,29,62,87,56,81,46,75,52,115,48,23,50,69,40,57,44,95,42,19,63,38,49,30,91,36,65,34,55,24,85,18,17,32,51,28,45,26,33,13,11,39,22,27,20,21,10,7,16,35,12,25,6,5,14,15,8,9,4,3,2,1]
  let Y : ℕ → ℕ := fun i => [0,1,2,3,4,9,8,15,14,5,6,25,12,35,16,7,10,21,20,27,22,39,11,13,33,26,45,28,51,32,17,18,85,24,55,34,65,36,91,30,49,38,63,19,42,95,44,57,40,69,50,23,48,115,52,75,46,81,56,87,62,29,31,58,93,64,99,68,77,54,119,60,133,66,161,72,175,74,105,37,70,111,76,117,80,123,86,41,43,82,129,88].getD i 0
  let P : ℕ → ℕ := fun i => [0,1,2,3,4,9,10,15,6,5,16,22,12,23,8,7,14,30,31,43,18,17,20,51,33,11,25,19,27,61,39,62,29,24,35,13,37,79,41,21,48,87,44,88].getD i 0
  let T : ℕ → ℕ := fun i => [0,1,2,3,4,9,10,15,15,15,16,22,22,23,23,23,23,30,31,43,43,43,43,51,51,51,51,51,51,61,61,62,62,62,62,62,62,79,79,79,79,87,87,88].getD i 0
  let B : ℕ → ℕ := fun i => [0,2,4,6,10,13,17,19,23,29,31,37,41,43].getD i 0
  have least (s : Set ℕ) (v : ℕ) (hv : v ∈ s) (hm : ∀ i < v, i ∉ s) : sInf s = v :=
    le_antisymm (Nat.sInf_le hv) (le_csInf ⟨v,hv⟩ (fun i hi => le_of_not_gt fun h => hm i h hi))
  let D := fun k => L.drop (88 - k)
  let A := fun (l : List ℕ) (m : ℕ) => m ∉ l ∧ 1 < Nat.gcd m (l.getD 1 0) ∧ Nat.gcd m (l.headD 0) = 1
  have cert : ∀ k < 88, D (k+1) = Y (k+4) :: D k ∧ A (D k) (Y (k+4)) ∧
      ∀ m < Y (k+4), ¬ A (D k) m := by
    unfold A D Y L
    decide +kernel
  have ht (k : ℕ) (hk : k ≤ 88) : terms k = D k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      obtain ⟨e,hm,hl⟩ := cert k hk
      rw [terms, ih (by omega), e]
      exact congrArg (fun x => x :: D k) (least {m | A (D k) m} _ hm hl)
  have cy : ∀ i < 89, 0 < i → (D i).reverse.getD (i-1) 0 = Y i := by
    unfold D L Y
    decide +kernel
  have hy (i : ℕ) (hi : 1 ≤ i) (hu : i ≤ 88) : y i = Y i := by
    rw [y, if_neg (by omega), ht i hu]
    exact cy i (by omega) hi
  have cs : ∀ j < 44, 1 ≤ j → T j ≤ 88 ∧
      (∀ m < j+1, 1 ≤ m → 1 ≤ P m ∧ P m ≤ T j ∧ Y (P m) = m) ∧
      1 ≤ Y (T j) ∧ Y (T j) ≤ j ∧ ∀ i < T j, 1 ≤ i → Y i ≠ Y (T j) := by
    unfold T P Y
    decide +kernel
  have hs (j : ℕ) (hj : 1 ≤ j) (hu : j ≤ 43) : S j = T j := by
    obtain ⟨htj,hp,h1,h2,hn⟩ := cs j (by omega) hj
    unfold S
    apply least
    · intro m hm hm'
      obtain ⟨h3,h4,h5⟩ := hp m (by omega) hm
      exact ⟨P m,h3,h4,(hy _ h3 (h4.trans htj)).trans h5⟩
    · intro k hk hk'
      obtain ⟨i,hi,hi',he⟩ := hk' _ h1 h2
      exact hn i (by omega) hi ((hy i hi (by omega)).symm.trans he)
  have cb : ∀ r < 13, B r < B (r+1) ∧ B (r+1) ≤ 43 ∧ T (B (r+1)) ≠ T (B r + 1) ∧
      ∀ j < B (r+1), B r < j → T j = T (B r + 1) := by
    unfold B T
    decide +kernel
  have hb (r : ℕ) (hr : r ≤ 13) : bnd r = B r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      obtain ⟨hlt,hu,hn,he⟩ := cb r hr
      rw [bnd, ih (by omega)]
      apply least
      · refine ⟨hlt, ?_⟩
        rw [hs _ (by omega) hu, hs (B r + 1) (by omega) (by omega)]
        exact hn
      · rintro j hj ⟨hl,hn'⟩
        apply hn'
        rw [hs j (by omega) (by omega), hs (B r + 1) (by omega) (by omega)]
        exact he j hj hl
  intro h
  have hh : bnd 13 - bnd 12 = Nat.nth Nat.Prime 8 - Nat.nth Nat.Prime 7 := h 13 (by decide)
  have hp : Nat.nth Nat.Prime 8 = 23 := Nat.nth_count (p := Nat.Prime) (by decide : Nat.Prime 23)
  have hq : Nat.nth Nat.Prime 7 = 19 := Nat.nth_count (p := Nat.Prime) (by decide : Nat.Prime 19)
  rw [hb 13 (by decide), hb 12 (by decide), hp, hq] at hh
  exact (by decide : (43 : ℕ) - 41 ≠ 23 - 19) hh
