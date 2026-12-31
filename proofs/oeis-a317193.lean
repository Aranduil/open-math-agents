import OMAStatements.S_oeis_a317193

open OMA.S_oeis_a317193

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
  apply List.ext_getElem
  · simp [pref]
  · intro i hi1 hi2
    simp only [pref, List.length_ofFn] at hi1
    simp only [pref, List.getElem_ofFn]
    by_cases him : i < m
    · rw [List.getElem_append_left (by simp [him])]
      simp
    · have hieq : i = m := by omega
      subst hieq
      rw [List.getElem_append_right (by simp)]
      simp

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

private lemma cnt_sum (m : ℕ) : cnt 0 m + cnt 1 m + cnt 2 m = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [cnt_succ, cnt_succ, cnt_succ]
    generalize trib m = c
    fin_cases c <;> simp <;> omega

private lemma flatMap_tribStep_stats (u : List (Fin 3)) :
    (u.flatMap tribStep).length = u.length + u.count 0 + u.count 1 ∧
    (u.flatMap tribStep).count 0 = u.length ∧
    (u.flatMap tribStep).count 1 = u.count 0 ∧
    (u.flatMap tribStep).count 2 = u.count 1 := by
  induction u with
  | nil => simp
  | cons c t ih =>
    rcases ih with ⟨hlen, h0, h1, h2⟩
    have hc_len : (tribStep c).length = 1 + (if c == 0 then 1 else 0) + (if c == 1 then 1 else 0) := by
      fin_cases c <;> decide
    have hc_0 : (tribStep c).count 0 = 1 := by fin_cases c <;> decide
    have hc_1 : (tribStep c).count 1 = if c == 0 then 1 else 0 := by fin_cases c <;> decide
    have hc_2 : (tribStep c).count 2 = if c == 1 then 1 else 0 := by fin_cases c <;> decide
    simp only [List.flatMap_cons, List.length_append, List.count_append, List.length_cons,
      List.count_cons, hc_len, hc_0, hc_1, hc_2]
    omega

private lemma L_eq (m : ℕ) : L m = m + cnt 0 m + cnt 1 m := by
  have h := (flatMap_tribStep_stats (pref m)).1
  simpa [L, cnt, pref_length] using h

private lemma cnt0_L (m : ℕ) : cnt 0 (L m) = m := by
  have h := (flatMap_tribStep_stats (pref m)).2.1
  unfold cnt
  rw [← pref_flatMap_eq_pref_L, h, pref_length]

private lemma cnt1_L (m : ℕ) : cnt 1 (L m) = cnt 0 m := by
  have h := (flatMap_tribStep_stats (pref m)).2.2.1
  unfold cnt
  rw [← pref_flatMap_eq_pref_L, h]

private lemma cnt2_L (m : ℕ) : cnt 2 (L m) = cnt 1 m := by
  have h := (flatMap_tribStep_stats (pref m)).2.2.2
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

private lemma tribStep_len_le (c : Fin 3) : (tribStep c).length ≤ 2 := by
  fin_cases c <;> decide

private lemma tribStep_head (c : Fin 3) : (tribStep c)[0]'(by have := tribStep_len_pos c; omega) = 0 := by
  fin_cases c <;> decide

private lemma trib_L (m : ℕ) : trib (L m) = 0 := by
  have hstep : 0 < (tribStep (trib m)).length := by have := tribStep_len_pos (trib m); omega
  have hlt : L m < (pref (L (m + 1))).length := by
    rw [pref_length, L_succ]; omega
  have h1 : (pref (L (m + 1)))[L m]'hlt = trib (L m) := by simp [pref]
  have h2 : (pref (L (m + 1)))[L m]'hlt = (tribStep (trib m))[0]'hstep := by
    have hidx : (pref (L m) ++ tribStep (trib m))[L m]'(by simpa [pref_length, L_succ] using hlt) =
        (tribStep (trib m))[0]'hstep := by
      rw [List.getElem_append_right (by simp [pref_length])]
      simp [pref_length]
    rw [← hidx]
    congr 1
    exact pref_L_succ m
  rw [← h1, h2, tribStep_head]

private lemma trib_L_add_one {m : ℕ} (hne : trib m ≠ 2) :
    trib (L m + 1) = if trib m = 0 then 1 else 2 := by
  have hstep_aux : ∀ c : Fin 3, c ≠ 2 → 1 < (tribStep c).length := by
    intro c hc; fin_cases c <;> simp_all [tribStep]
  have hval_aux : ∀ (c : Fin 3) (hc : c ≠ 2),
      (tribStep c)[1]'(hstep_aux c hc) = if c = 0 then 1 else 2 := by
    intro c hc
    fin_cases c
    · rfl
    · rfl
    · exact absurd rfl hc
  have hstep : 1 < (tribStep (trib m)).length := hstep_aux (trib m) hne
  have hlt : L m + 1 < (pref (L (m + 1))).length := by
    rw [pref_length, L_succ]; omega
  have h1 : (pref (L (m + 1)))[L m + 1]'hlt = trib (L m + 1) := by simp [pref]
  have h2 : (pref (L (m + 1)))[L m + 1]'hlt = (tribStep (trib m))[1]'hstep := by
    have hidx : (pref (L m) ++ tribStep (trib m))[L m + 1]'(by
        simpa [pref_length, L_succ] using hlt) = (tribStep (trib m))[1]'hstep := by
      rw [List.getElem_append_right (by simp [pref_length])]
      simp [pref_length]
    rw [← hidx]
    congr 1
    exact pref_L_succ m
  rw [← h1, h2, hval_aux (trib m) hne]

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

private lemma trib_eq_zero_iff (i : ℕ) : trib i = 0 ↔ ∃ m : ℕ, i = L m := by
  constructor
  · intro h0
    obtain ⟨m, h1, h2⟩ := exists_L_interval i
    rw [L_succ] at h2
    have hlen : (tribStep (trib m)).length ≤ 2 := tribStep_len_le (trib m)
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact ⟨m, rfl⟩
    · have hieq : i = L m + 1 := by omega
      have hne2 : trib m ≠ 2 := by
        intro h2m
        rw [h2m] at h2
        simp [tribStep] at h2
        omega
      have hval := trib_L_add_one hne2
      rw [← hieq, h0] at hval
      split_ifs at hval <;> exact absurd hval (by decide)
  · rintro ⟨m, rfl⟩
    exact trib_L m

private lemma trib_eq_one_iff (i : ℕ) : trib i = 1 ↔ ∃ m : ℕ, i = L (L m) + 1 := by
  constructor
  · intro h1
    obtain ⟨k, hk1, hk2⟩ := exists_L_interval i
    rw [L_succ] at hk2
    have hlen : (tribStep (trib k)).length ≤ 2 := tribStep_len_le (trib k)
    rcases eq_or_lt_of_le hk1 with rfl | hgt
    · rw [trib_L] at h1
      exact absurd h1 (by decide)
    · have hieq : i = L k + 1 := by omega
      have hne2 : trib k ≠ 2 := by
        intro h2k
        rw [h2k] at hk2
        simp [tribStep] at hk2
        omega
      have hval := trib_L_add_one hne2
      rw [← hieq, h1] at hval
      have hk0 : trib k = 0 := by
        by_contra hne0
        rw [if_neg hne0] at hval
        exact absurd hval (by decide)
      obtain ⟨m, rfl⟩ := (trib_eq_zero_iff k).mp hk0
      exact ⟨m, hieq⟩
  · rintro ⟨m, rfl⟩
    have h0 : trib (L m) = 0 := trib_L m
    have hval := trib_L_add_one (m := L m) (by rw [h0]; decide)
    simpa [h0] using hval

-- Explicit closed-form greedy sequences X0, Y0, D0, S0
def X0 (n : ℕ) : ℕ := if n = 0 then 0 else n + cnt 0 (n - 1)
def Y0 (n : ℕ) : ℕ := if n = 0 then 0 else 2 * n + cnt 0 (n - 1) + cnt 1 (n - 1)
def D0 (n : ℕ) : ℕ := if n = 0 then 0 else n + cnt 1 (n - 1)
def S0 (n : ℕ) : ℕ := if n = 0 then 0 else 3 * n + 2 * cnt 0 (n - 1) + cnt 1 (n - 1)

private lemma inc (c : Fin 3) {n : ℕ} (hn : 1 ≤ n) :
    n+1 + cnt c n = n + cnt c (n-1) + if trib (n-1)=c then 2 else 1 := by
  have h := cnt_succ c (n-1)
  rw [Nat.sub_add_cancel hn] at h
  rw [h]; split_ifs <;> omega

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
  simp only [Fin.isValue, zero_ne_one, ↓reduceIte, add_zero, cnt1_L, cnt0_L]
  rw [L_eq (L (m - 1)), cnt0_L, cnt1_L, L_eq (m - 1)]
  omega

-- Every missing value of A is the next value after a jump starts.
-- The index function lists these jumps in order.
private lemma partition (A B idx : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P]
    (first : A 1=1)
    (step : ∀ n, 1 ≤ n → A (n+1) = A n + if P (n-1) then 2 else 1)
    (skip : ∀ k, 1 ≤ k → B k = A (idx (k-1)+1)+1)
    (hits : ∀ i, P i ↔ ∃ k, i=idx k) (mono : StrictMono idx) (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {x | 0 < x ∧ ¬ ∃ k, 1 ≤ k ∧ k < n ∧ (x=A k ∨ x=B k)} (A n) ∧
      ∀ k, 1 ≤ k → k < n → B k < B n := by
  have lt {i j} (hi : 1 ≤ i) (h : i < j) : A i < A j := by
    induction j,h using Nat.le_induction with
    | base => change A i < A (i+1); have := step i hi; split at this <;> omega
    | succ j hj ih => have := step j (by omega); split at this <;> omega
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · rcases hn.eq_or_lt with h|h
    · rw [← h,first]; omega
    · have := lt le_rfl h; omega
  · rintro ⟨k,hk,g,e|e⟩
    · have := lt hk g; omega
    rw [skip k hk] at e
    let j := idx (k-1)+1
    have a := step j (by unfold j; omega)
    rw [Nat.add_sub_cancel,if_pos ((hits _).mpr ⟨k-1,rfl⟩)] at a
    change A n=A j+1 at e
    rcases lt_trichotomy n j with l|l|l
    · have := lt hn l; omega
    · rw [l] at e; omega
    rcases (show j+1 ≤ n from l).eq_or_lt with g|g
    · rw [← g] at e; omega
    have := lt (by omega) g; omega
  · rintro x ⟨hx,h⟩
    by_contra! e
    apply h
    clear h
    induction n,hn using Nat.le_induction with
    | base => omega
    | succ n hn ih =>
      by_cases a : x < A n
      · obtain ⟨k,b,c,d⟩ := ih a
        exact ⟨k,b,by omega,d⟩
      by_cases b : x=A n
      · exact ⟨n,hn,by omega,Or.inl b⟩
      have u := step n hn
      split at u
      · rename_i hp
        obtain ⟨k,hk⟩ := (hits _).mp hp
        have g : k ≤ idx k := mono.id_le k
        refine ⟨k+1,by omega,by omega,Or.inr ?_⟩
        rw [skip _ (by omega),Nat.add_sub_cancel,←hk,Nat.sub_add_cancel hn]
        omega
      omega
  · intro k hk l
    rw [skip k hk,skip n hn]
    exact Nat.succ_lt_succ (lt (by omega) (Nat.succ_lt_succ (mono (by omega))))

private lemma X0_Y0_isGreedyPair : IsGreedyPair X0 Y0 := by
  refine ⟨rfl,by decide,by decide,fun n hn => ?_⟩
  have pos : 1 ≤ n := by omega
  obtain ⟨h,m⟩ := partition X0 Y0 L (fun i => trib i=0) (by decide)
    (fun k e => by simpa [X0,show k ≠ 0 by omega] using inc 0 e)
    (fun _ e => Y0_eq_X0_skip e) trib_eq_zero_iff L_strictMono n pos
  have d := (partition D0 S0 (fun i => L (L i)+1) (fun i => trib i=1) (by decide)
    (fun k e => by simpa [D0,show k ≠ 0 by omega] using inc 1 e)
    (fun _ e => S0_eq_D0_skip e) trib_eq_one_iff
    (fun _ _ l => Nat.succ_lt_succ (L_strictMono (L_strictMono l))) n pos).1
  have q := Y0_sub_X0 pos
  have w := X0_lt_Y0 pos
  have a := h.1.1
  refine ⟨⟨⟨a,fun u => u.elim (by change X0 n=0 → _; omega) h.1.2⟩,
      fun x g => h.2 ⟨g.1,fun u => g.2 (Or.inr u)⟩⟩,⟨⟨w,?_,?_⟩,?_⟩⟩
  · rintro (e|⟨k,l,r,g⟩)
    · change Y0 n=0 at e; omega
    have := m k l r
    have := X0_lt_Y0 l
    omega
  · rintro ⟨k,l,r,g⟩
    rw [q,Y0_sub_X0 l,Y0_add_X0 l] at g
    exact d.1.2 ⟨k,l,r,g⟩
  · rintro y ⟨g,_,e⟩
    have z : D0 n ≤ y-X0 n := by
      refine d.2 ⟨by omega,?_⟩
      rintro ⟨k,l,r,u⟩
      exact e ⟨k,l,r,by rwa [Y0_sub_X0 l,Y0_add_X0 l]⟩
    omega

lemma greedyPair_unique {X Y : ℕ → ℕ} (h : IsGreedyPair X Y) :
    ∀ n : ℕ, 1 ≤ n → X n = X0 n ∧ Y n = Y0 n := by
  have h0 := X0_Y0_isGreedyPair
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with rfl | hn2
    · exact ⟨by rw [h.2.1]; decide, by rw [h.2.2.1]; decide⟩
    · have u : Used X Y n = Used X0 Y0 n := by
        funext x; apply propext; rw [Used,Used,h.1,h0.1]; grind
      have f : Forbidden X Y n = Forbidden X0 Y0 n := by
        funext x; apply propext; rw [Forbidden,Forbidden]; grind
      obtain ⟨hx,hy⟩ := h.2.2.2 n hn2
      obtain ⟨x,y⟩ := h0.2.2.2 n hn2
      rw [u] at hx hy
      have e := hx.unique x
      rw [e,f] at hy
      exact ⟨e,hy.unique y⟩

private lemma diff_X0_Y0 {n : ℕ} (hn : 1 ≤ n) :
    (2 * (X0 (n + 1) : ℤ) - Y0 (n + 1)) - (2 * (X0 n : ℤ) - Y0 n) = phi (trib (n - 1)) := by
  have h1 : n ≠ 0 := by omega
  have h2 : n + 1 ≠ 0 := by omega
  have hc0 := cnt_succ 0 (n - 1)
  have hc1 := cnt_succ 1 (n - 1)
  have hsub : n - 1 + 1 = n := by omega
  rw [hsub] at hc0 hc1
  simp only [X0, Y0, h1, h2, ↓reduceIte, Nat.add_sub_cancel, hc0, hc1]
  push_cast
  generalize trib (n - 1) = c
  fin_cases c <;> simp [phi] <;> omega

theorem main_proof : ∀ X Y : ℕ → ℕ, IsGreedyPair X Y → ∀ n : ℕ, 1 ≤ n →
    (2 * (X (n + 1) : ℤ) - Y (n + 1)) - (2 * (X n : ℤ) - Y n) = phi (trib (n - 1)) := by
  intro X Y h n hn
  obtain ⟨hXn, hYn⟩ := greedyPair_unique h n hn
  obtain ⟨hXn1, hYn1⟩ := greedyPair_unique h (n + 1) (by omega)
  rw [hXn, hYn, hXn1, hYn1]
  exact diff_X0_Y0 hn

end DSSTrib

theorem OMA.solution : type_of% @OMA.S_oeis_a317193.main :=
  DSSTrib.main_proof
