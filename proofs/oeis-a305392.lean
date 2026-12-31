import OMAStatements.S_oeis_a305392

-- Credit: @CydeWeys (original project proof)
-- Source: https://oeis.org/A305392
-- Source: https://doi.org/10.37236/8905 (Dekking, Shallit and Sloane, 2020)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/170262
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402612

open OMA.S_oeis_a305392

namespace DSSTrib

-- =========================================================================
-- Reusable Dekking-Shallit-Sloane (2020) Greedy-Queens / Tribonacci Core
-- =========================================================================

private lemma tribWord_prefix_step : ∀ k : ℕ, tribWord k <+: tribWord (k + 1)
  | 0 => ⟨[1], rfl⟩
  | k + 1 => by
    obtain ⟨t, ht⟩ := tribWord_prefix_step k
    refine ⟨t.flatMap tribStep, ?_⟩
    change (tribWord k).flatMap tribStep ++ t.flatMap tribStep = (tribWord (k + 1)).flatMap tribStep
    rw [← List.flatMap_append, ht]

private lemma tribWord_prefix {j k : ℕ} (h : j ≤ k) : tribWord j <+: tribWord k := by
  induction k, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ m _ ih => exact ih.trans (tribWord_prefix_step m)

private lemma flatMap_tribStep_length_ge (l : List (Fin 3)) :
    l.length ≤ (l.flatMap tribStep).length := by
  induction l with
  | nil => simp
  | cons c t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hc : 1 ≤ (tribStep c).length := by fin_cases c <;> decide
    omega

private lemma tribWord_length_ge : ∀ k : ℕ, k + 1 ≤ (tribWord k).length
  | 0 => by decide
  | k + 1 => by
    have hp : [0] <+: tribWord k := tribWord_prefix (Nat.zero_le k)
    obtain ⟨t, ht⟩ := hp
    have hlen : (tribWord k).length = 1 + t.length := by
      rw [← ht, List.length_append, List.length_singleton]
    have hstep : (tribWord (k + 1)).length = 2 + (t.flatMap tribStep).length := by
      change ((tribWord k).flatMap tribStep).length = _
      rw [← ht, List.flatMap_append, List.length_append]
      rfl
    have hge := flatMap_tribStep_length_ge t
    have ih := tribWord_length_ge k
    omega

private lemma getD_of_prefix {α : Type*} {l1 l2 : List α} (h : l1 <+: l2) {i : ℕ}
    (hi : i < l1.length) (d : α) : l2.getD i d = l1.getD i d := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma tribWord_getD_eq {n k : ℕ} (h : n ≤ k) : (tribWord k).getD n 0 = trib n := by
  unfold trib
  exact getD_of_prefix (tribWord_prefix h) (by have := tribWord_length_ge n; omega) 0

private def pref (m : ℕ) : List (Fin 3) :=
  List.ofFn fun i : Fin m => trib i.1

private lemma pref_length (m : ℕ) : (pref m).length = m := by
  simp [pref]

private lemma pref_eq_take {m k : ℕ} (h : m ≤ k) : pref m = (tribWord k).take m := by
  have hlen : m ≤ (tribWord k).length := by have := tribWord_length_ge k; omega
  apply List.ext_getElem
  · simp [pref, hlen]
  · intro i hi1 hi2
    have him : i < m := by simpa [pref] using hi1
    have hiw : i < (tribWord k).length := by omega
    simp only [pref, List.getElem_ofFn, List.getElem_take]
    have hget : (tribWord k).getD i 0 = (tribWord k)[i]'hiw := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw]
    rw [← hget, tribWord_getD_eq (by omega)]

private lemma pref_succ (m : ℕ) : pref (m + 1) = pref m ++ [trib m] := by
  exact (List.ofFn_succ' (fun i : Fin (m+1) => trib i.1)).trans List.concat_eq_append

private def L (m : ℕ) : ℕ :=
  ((pref m).flatMap tribStep).length

private lemma pref_flatMap_eq_pref_L (m : ℕ) : (pref m).flatMap tribStep = pref (L m) := by
  let k := max m (L m)
  have hmk : m ≤ k := le_max_left _ _
  have hLk : L m ≤ k := le_max_right _ _
  have hpref1 : pref m <+: tribWord k := by
    rw [pref_eq_take hmk]
    exact List.take_prefix m (tribWord k)
  obtain ⟨t, ht⟩ := hpref1
  have hpref2 : (pref m).flatMap tribStep <+: tribWord (k + 1) := by
    refine ⟨t.flatMap tribStep, ?_⟩
    change (pref m).flatMap tribStep ++ t.flatMap tribStep = (tribWord k).flatMap tribStep
    rw [← List.flatMap_append, ht]
  have htake : (pref m).flatMap tribStep = (tribWord (k + 1)).take (L m) := by
    obtain ⟨s, hs⟩ := hpref2
    rw [← hs]
    exact (List.take_left' (rfl : ((pref m).flatMap tribStep).length = L m)).symm
  rw [htake, ← pref_eq_take (by omega : L m ≤ k + 1)]

private def cnt (a : Fin 3) (m : ℕ) : ℕ :=
  (pref m).count a

private lemma cnt_zero (a : Fin 3) : cnt a 0 = 0 := rfl

private lemma cnt_succ (a : Fin 3) (m : ℕ) :
    cnt a (m + 1) = cnt a m + (if trib m = a then 1 else 0) := by
  unfold cnt
  rw [pref_succ, List.count_append, List.count_singleton]
  by_cases h : trib m = a <;> simp [h]

/-- Each block contributes one zero, and a one precisely for the input zero. -/
private lemma flatMap_tribStep_stats (u : List (Fin 3)) :
    (u.flatMap tribStep).length = u.length + u.count 0 + u.count 1 ∧
    (u.flatMap tribStep).count 0 = u.length ∧
    (u.flatMap tribStep).count 1 = u.count 0 := by
  induction u with
  | nil => simp
  | cons c t ih =>
    have table : ∀ c : Fin 3, (tribStep c).length =
          1 + (if c == 0 then 1 else 0) + (if c == 1 then 1 else 0) ∧
        (tribStep c).count 0 = 1 ∧ (tribStep c).count 1 = if c == 0 then 1 else 0 := by decide
    obtain ⟨hl,h0,h1⟩ := table c
    simp only [List.flatMap_cons,List.length_append,List.count_append,
      List.length_cons,List.count_cons,hl,h0,h1]
    omega

private lemma L_eq (m : ℕ) : L m = m + cnt 0 m + cnt 1 m := by
  have h := (flatMap_tribStep_stats (pref m)).1
  simpa [L, cnt, pref_length] using h

private lemma cnt0_L (m : ℕ) : cnt 0 (L m) = m := by
  have h := (flatMap_tribStep_stats (pref m)).2.1
  unfold cnt
  rw [← pref_flatMap_eq_pref_L, h, pref_length]

private lemma cnt1_L (m : ℕ) : cnt 1 (L m) = cnt 0 m := by
  have h := (flatMap_tribStep_stats (pref m)).2.2
  unfold cnt
  rw [← pref_flatMap_eq_pref_L, h]

private lemma pref_L_succ (m : ℕ) : pref (L (m + 1)) = pref (L m) ++ tribStep (trib m) := by
  rw [← pref_flatMap_eq_pref_L, ← pref_flatMap_eq_pref_L, pref_succ, List.flatMap_append]
  simp

private lemma L_succ (m : ℕ) : L (m + 1) = L m + (tribStep (trib m)).length := by
  have h := congrArg List.length (pref_L_succ m)
  simpa [pref_length] using h

private lemma tribStep_len_pos (c : Fin 3) : 1 ≤ (tribStep c).length := by
  fin_cases c <;> decide

/-- Decode both distinguished letters in the same block. The allowed
offsets and the two tests depend only on the letter that is expanded. -/
private lemma decode (m i : ℕ) (hi : i < (tribStep (trib m)).length) :
    (trib (L m+i) = 0 ↔ i = 0) ∧
    (trib (L m+i) = 1 ↔ i = 1 ∧ trib m = 0) := by
  have ht : L m+i < (pref (L (m+1))).length := by rw [pref_length,L_succ]; omega
  have e : (pref (L (m+1)))[L m+i]? = (pref (L m) ++ tribStep (trib m))[L m+i]? :=
    congrArg (fun l : List (Fin 3) => l[L m+i]?) (pref_L_succ m)
  rw [List.getElem?_eq_getElem ht, List.getElem?_append_right (by rw [pref_length];omega),
    pref_length, Nat.add_sub_cancel_left,List.getElem?_eq_getElem hi] at e
  have q : trib (L m+i) = (tribStep (trib m))[i] := by
    simpa [pref] using e
  have table : ∀ c : Fin 3, ∀ j : Fin (tribStep c).length,
      ((tribStep c)[j.val]'j.isLt = 0 ↔ j.val = 0) ∧
      ((tribStep c)[j.val]'j.isLt = 1 ↔ j.val = 1 ∧ c = 0) := by decide
  rw [q]
  exact table _ ⟨i,hi⟩

private lemma trib_L (m : ℕ) : trib (L m) = 0 :=
  (decode m 0 (tribStep_len_pos _)).1.mpr rfl

private lemma L_zero : L 0 = 0 := rfl

private lemma L_strictMono : StrictMono L := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  rw [L_succ]
  have := tribStep_len_pos (trib m)
  omega

private lemma le_L (m : ℕ) : m ≤ L m := by
  rw [L_eq]; omega

private lemma exists_L_interval (i : ℕ) : ∃ m : ℕ, L m ≤ i ∧ i < L (m + 1) := by
  induction i with
  | zero =>
    refine ⟨0, by simp [L_zero], ?_⟩
    have := L_strictMono (Nat.zero_lt_one)
    simpa [L_zero] using this
  | succ i ih =>
    obtain ⟨m, h1, h2⟩ := ih
    by_cases hlt : i + 1 < L (m + 1)
    · exact ⟨m, by omega, hlt⟩
    · have heq : i + 1 = L (m + 1) := by omega
      exact ⟨m + 1, by omega, by rw [heq]; exact L_strictMono (Nat.lt_succ_self (m + 1))⟩

private lemma locate (n : ℕ) :
    ∃ m i, n = L m+i ∧ i < (tribStep (trib m)).length := by
  obtain ⟨m,l,h⟩ := exists_L_interval n
  rw [L_succ] at h
  exact ⟨m,n-L m,by omega,by omega⟩

private lemma trib_eq_zero_iff (n : ℕ) : trib n = 0 ↔ ∃ m, n = L m := by
  constructor
  · intro h
    obtain ⟨m,i,rfl,hi⟩ := locate n
    exact ⟨m,by rw [(decode m i hi).1.mp h,Nat.add_zero]⟩
  · rintro ⟨m,rfl⟩
    exact trib_L m

private lemma trib_eq_one_iff (n : ℕ) : trib n = 1 ↔ ∃ m, n = L (L m) + 1 := by
  constructor
  · intro h
    obtain ⟨k,i,rfl,hi⟩ := locate n
    obtain ⟨rfl,hk⟩ := (decode k i hi).2.mp h
    obtain ⟨m,rfl⟩ := (trib_eq_zero_iff k).mp hk
    exact ⟨m,rfl⟩
  · rintro ⟨m,rfl⟩
    exact (decode (L m) 1 (by rw [trib_L];decide)).2.mpr ⟨rfl,trib_L m⟩

-- Explicit closed-form greedy sequences X0, Y0, D0, S0
def X0 (n : ℕ) : ℕ := if n = 0 then 0 else n + cnt 0 (n - 1)
def Y0 (n : ℕ) : ℕ := if n = 0 then 0 else 2 * n + cnt 0 (n - 1) + cnt 1 (n - 1)
def D0 (n : ℕ) : ℕ := if n = 0 then 0 else n + cnt 1 (n - 1)
def S0 (n : ℕ) : ℕ := if n = 0 then 0 else 3 * n + 2 * cnt 0 (n - 1) + cnt 1 (n - 1)

private lemma X0_succ {n : ℕ} (hn : 1 ≤ n) :
    X0 (n + 1) = X0 n + (if trib (n - 1) = 0 then 2 else 1) := by
  have h1 : n ≠ 0 := by omega
  have h2 : n + 1 ≠ 0 := by omega
  simp only [X0, h1, h2, ↓reduceIte, Nat.add_sub_cancel]
  have hsub : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hsub, cnt_succ]
  split_ifs <;> omega

private lemma D0_succ {n : ℕ} (hn : 1 ≤ n) :
    D0 (n + 1) = D0 n + (if trib (n - 1) = 1 then 2 else 1) := by
  have h1 : n ≠ 0 := by omega
  have h2 : n + 1 ≠ 0 := by omega
  simp only [D0, h1, h2, ↓reduceIte, Nat.add_sub_cancel]
  have hsub : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hsub, cnt_succ]
  split_ifs <;> omega

private lemma Y0_sub_X0 {n : ℕ} (hn : 1 ≤ n) : Y0 n - X0 n = D0 n := by
  have h1 : n ≠ 0 := by omega
  simp only [X0, Y0, D0, h1, ↓reduceIte]
  omega

private lemma Y0_add_X0 {n : ℕ} (hn : 1 ≤ n) : Y0 n + X0 n = S0 n := by
  have h1 : n ≠ 0 := by omega
  simp only [X0, Y0, S0, h1, ↓reduceIte]
  omega

private lemma X0_lt_Y0 {n : ℕ} (hn : 1 ≤ n) : X0 n < Y0 n := by
  have h1 : n ≠ 0 := by omega
  simp only [X0, Y0, h1, ↓reduceIte]
  omega

private lemma Y0_eq_X0_skip {m : ℕ} (hm : 1 ≤ m) : Y0 m = X0 (L (m - 1) + 1) + 1 := by
  have h1 : m ≠ 0 := by omega
  have h2 : L (m - 1) + 1 ≠ 0 := by omega
  simp only [Y0, X0, h1, h2, ↓reduceIte, Nat.add_sub_cancel]
  rw [cnt0_L, L_eq]
  omega

private lemma S0_eq_D0_skip {m : ℕ} (hm : 1 ≤ m) : S0 m = D0 (L (L (m - 1)) + 2) + 1 := by
  have h1 : m ≠ 0 := by omega
  have h2 : L (L (m - 1)) + 2 ≠ 0 := by omega
  simp only [S0, D0, h1, h2, ↓reduceIte]
  have hsub : L (L (m - 1)) + 2 - 1 = L (L (m - 1)) + 1 := by omega
  rw [hsub, cnt_succ, trib_L]
  rw [if_neg (show (0 : Fin 3) ≠ 1 by decide),Nat.add_zero,cnt1_L,cnt0_L]
  rw [L_eq (L (m - 1)), cnt0_L, cnt1_L, L_eq (m - 1)]
  omega

-- Generic complementary skip-partition lemma
private lemma skip_strictMono {A : ℕ → ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hstep : ∀ n, 1 ≤ n → A (n + 1) = A n + (if P (n - 1) then 2 else 1))
    {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : A i < A j := by
  induction j, hij using Nat.le_induction with
  | base => change A i < A (i+1); rw [hstep i hi]; split <;> omega
  | succ m hm ih => have := hstep m (by omega); split_ifs at this <;> omega

private lemma skip_disjoint {A B idx : ℕ → ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hstep : ∀ n, 1 ≤ n → A (n + 1) = A n + (if P (n - 1) then 2 else 1))
    (hB : ∀ m, 1 ≤ m → B m = A (idx (m - 1) + 1) + 1)
    (hP : ∀ m, P (idx m))
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) : A n ≠ B m := by
  rw [hB m hm]
  let k := idx (m-1)+1
  have hs := hstep k (Nat.succ_pos _)
  rw [show k-1 = idx (m-1) by rfl, if_pos (hP _)] at hs
  change A n ≠ A k + 1
  rcases lt_trichotomy n k with h | rfl | h
  · have := skip_strictMono hstep hn h; omega
  · omega
  · rcases eq_or_lt_of_le (show k+1 ≤ n from h) with rfl | h'
    · omega
    · have := skip_strictMono hstep (by omega) h'; omega

private lemma skip_cover {A B idx : ℕ → ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hA1 : A 1 = 1)
    (hstep : ∀ n, 1 ≤ n → A (n + 1) = A n + (if P (n - 1) then 2 else 1))
    (hB : ∀ m, 1 ≤ m → B m = A (idx (m - 1) + 1) + 1)
    (hP : ∀ i, P i → ∃ m, i = idx m)
    (hidx_ge : ∀ m, m ≤ idx m)
    {n x : ℕ} (hn : 1 ≤ n) (hx1 : 1 ≤ x) (hxA : x < A n) :
    (∃ k, 1 ≤ k ∧ k < n ∧ x = A k) ∨ (∃ m, 1 ≤ m ∧ m < n ∧ x = B m) := by
  induction n, hn using Nat.le_induction with
  | base => omega
  | succ n hn ih =>
    rcases lt_trichotomy x (A n) with lt | rfl | gt
    · rcases ih lt with ⟨k, hk, hkn, e⟩ | ⟨m, hm, hmn, e⟩
      · exact .inl ⟨k, hk, by omega, e⟩
      · exact .inr ⟨m, hm, by omega, e⟩
    · exact .inl ⟨n, hn, by omega, rfl⟩
    · have hs := hstep n hn
      split_ifs at hs with hp
      · obtain ⟨m, hm⟩ := hP _ hp
        have := hidx_ge m
        refine .inr ⟨m+1, by omega, by omega, ?_⟩
        rw [hB _ (by omega), Nat.add_sub_cancel, show idx m + 1 = n by omega]
        omega
      · omega

private lemma X0_Y0_isGreedyPair : IsGreedyPair X0 Y0 := by
  refine ⟨rfl, by decide, by decide, fun n hn => ⟨?_, ?_⟩⟩
  · constructor
    · refine ⟨by simp [X0, show n ≠ 0 by omega]; omega, ?_⟩
      rintro (h0 | ⟨k, hk1, hkn, hXk | hYk⟩)
      · simp [X0, Y0, show n ≠ 0 by omega] at h0
      · have := skip_strictMono (P := fun i => trib i = 0) (fun m hm => X0_succ hm) hk1 hkn
        omega
      · exact skip_disjoint (P := fun i => trib i = 0) (idx := L)
          (fun m hm => X0_succ hm) (fun m hm => Y0_eq_X0_skip hm) trib_L (by omega) hk1 hYk
    · intro x ⟨hxpos, hnot⟩
      by_contra hlt
      push Not at hlt
      have hcov := skip_cover (P := fun i => trib i = 0) (idx := L)
        (by decide) (fun m hm => X0_succ hm) (fun m hm => Y0_eq_X0_skip hm)
        (fun i hi => (trib_eq_zero_iff i).mp hi) le_L (by omega) hxpos hlt
      rcases hcov with ⟨k, hk1, hkn, rfl⟩ | ⟨m, hm1, hmn, rfl⟩
      · exact hnot (Or.inr ⟨k, hk1, hkn, Or.inl rfl⟩)
      · exact hnot (Or.inr ⟨m, hm1, hmn, Or.inr rfl⟩)
  · constructor
    · refine ⟨X0_lt_Y0 (by omega), ?_, ?_⟩
      · rintro (h0 | ⟨k, hk1, hkn, hXk | hYk⟩)
        · rw [show Y0 0=0 from rfl] at h0
          have := X0_lt_Y0 (n:=n) (by omega)
          omega
        · exact (skip_disjoint (P := fun i => trib i = 0) (idx := L)
            (fun m hm => X0_succ hm) (fun m hm => Y0_eq_X0_skip hm) trib_L hk1 (by omega)) hXk.symm
        · have h1 := Y0_eq_X0_skip hk1
          have h2 := Y0_eq_X0_skip (by omega : 1 ≤ n)
          have hLlt : L (k - 1) + 1 < L (n - 1) + 1 := by
            have := L_strictMono (show k - 1 < n - 1 by omega)
            omega
          have := skip_strictMono (P := fun i => trib i = 0) (fun m hm => X0_succ hm) (by omega) hLlt
          omega
      · rintro ⟨k, hk1, hkn, hDk | hSk⟩
        · rw [Y0_sub_X0 (by omega), Y0_sub_X0 hk1] at hDk
          have := skip_strictMono (P := fun i => trib i = 1) (fun m hm => D0_succ hm) hk1 hkn
          omega
        · rw [Y0_sub_X0 (by omega), Y0_add_X0 hk1] at hSk
          have hP : ∀ m, trib (L (L m) + 1) = 1 := fun m => (trib_eq_one_iff _).mpr ⟨m, rfl⟩
          exact skip_disjoint (P := fun i => trib i = 1) (idx := fun m => L (L m) + 1)
            (fun m hm => D0_succ hm) (fun m hm => S0_eq_D0_skip hm) hP (by omega) hk1 hSk
    · intro y ⟨hygt, _, hnotF⟩
      by_contra hlt
      push Not at hlt
      have hd1 : 1 ≤ y - X0 n := by omega
      have hdlt : y - X0 n < D0 n := by
        have := Y0_sub_X0 (by omega : 1 ≤ n)
        omega
      have hidx_ge : ∀ m, m ≤ L (L m) + 1 := fun m => by
        have h1 := le_L m
        have h2 := le_L (L m)
        omega
      have hcov := skip_cover (P := fun i => trib i = 1) (idx := fun m => L (L m) + 1)
        (by decide) (fun m hm => D0_succ hm) (fun m hm => S0_eq_D0_skip hm)
        (fun i hi => (trib_eq_one_iff i).mp hi) hidx_ge (by omega) hd1 hdlt
      rcases hcov with ⟨k, hk1, hkn, hEq⟩ | ⟨m, hm1, hmn, hEq⟩
      · exact hnotF ⟨k, hk1, hkn, Or.inl (by rw [Y0_sub_X0 hk1]; exact hEq)⟩
      · exact hnotF ⟨m, hm1, hmn, Or.inr (by rw [Y0_add_X0 hm1]; exact hEq)⟩

lemma greedyPair_unique {X Y : ℕ → ℕ} (h : IsGreedyPair X Y) :
    ∀ n : ℕ, 1 ≤ n → X n = X0 n ∧ Y n = Y0 n := by
  have h0 := X0_Y0_isGreedyPair
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with rfl | hn2
    · exact ⟨by rw [h.2.1]; decide, by rw [h.2.2.1]; decide⟩
    · have hU (m) : Used X Y n m ↔ Used X0 Y0 n m := by
        unfold Used
        rw [h.1, h0.1]
        apply or_congr Iff.rfl
        exact exists_congr fun k => by grind
      have hF (d) : Forbidden X Y n d ↔ Forbidden X0 Y0 n d :=
        exists_congr fun k => by grind
      obtain ⟨hX, hY⟩ := h.2.2.2 n hn2
      obtain ⟨hX0, hY0⟩ := h0.2.2.2 n hn2
      simp only [hU] at hX
      have hx := hX.unique hX0
      simp only [hx, hU, hF] at hY
      exact ⟨hx, hY.unique hY0⟩

-- =========================================================================
-- A305392-specific Dekking conjugation identity
-- =========================================================================

private def phi (c : Fin 3) : ℕ :=
  if c = 0 then 2 else 1

private def tribStep4 (c : Fin 3) : List (Fin 3) :=
  (((tribStep c).flatMap tribStep).flatMap tribStep).flatMap tribStep

private lemma conj_letter (c : Fin 3) :
    [2, 1, 2, 1, 2, 1] ++ delta c = (tribStep4 c).map phi ++ [2, 1, 2, 1, 2, 1] := by
  fin_cases c <;> decide

private lemma conj_list (u : List (Fin 3)) :
    [2, 1, 2, 1, 2, 1] ++ u.flatMap delta =
      (u.flatMap tribStep4).map phi ++ [2, 1, 2, 1, 2, 1] := by
  induction u with
  | nil => simp
  | cons c t ih =>
    simp only [List.flatMap_cons, List.map_append]
    rw [← List.append_assoc,conj_letter,List.append_assoc,ih,List.append_assoc]

private lemma tribWord_flatMap_step4 (k : ℕ) :
    (tribWord k).flatMap tribStep4 = tribWord (k + 4) := by
  simp only [tribWord, List.flatMap_assoc]
  congr 1
  funext x
  simp [tribStep4, List.flatMap_assoc]

private lemma dekkingWord_eq_phi (m : ℕ) : dekkingWord m = phi (trib m) := by
  unfold dekkingWord
  rw [conj_list, tribWord_flatMap_step4]
  have hlen : m < (tribWord (m + 4)).length := by
    have := tribWord_length_ge (m + 4); omega
  have hlen_map : m < ((tribWord (m + 4)).map phi).length := by simpa using hlen
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen_map,
    List.getElem?_eq_getElem hlen_map, Option.getD_some, List.getElem_map]
  have hget : (tribWord (m + 4)).getD m 0 = (tribWord (m + 4))[m]'hlen := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  rw [← hget, tribWord_getD_eq (by omega)]

end DSSTrib

theorem OMA.solution : type_of% @OMA.S_oeis_a305392.main := by
  intro X Y hXY n hn
  obtain ⟨hXn, _⟩ := DSSTrib.greedyPair_unique hXY n hn
  obtain ⟨hXn1, _⟩ := DSSTrib.greedyPair_unique hXY (n + 1) (by omega)
  have hdiff : X (n + 1) - X n = if trib (n - 1) = 0 then 2 else 1 := by
    rw [hXn1, hXn, DSSTrib.X0_succ hn]
    omega
  refine ⟨?_, hdiff⟩
  rw [hdiff, DSSTrib.dekkingWord_eq_phi]
  rfl
