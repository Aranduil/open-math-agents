import OMAReductions.R_oeis_a337648_R1_H2_R1_H3_R1

-- Step oeis-a337648.R1.H2.R1.H3.R1.H1
-- Credit: @charlesbreeze
-- Credit: Sudharsan Rajendiran (A337648 statement and extendability model)
-- Source: https://oeis.org/A337648
-- Source: https://oeis.org/A336957
-- Credit: @Ciphore (R1)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/120187
-- Credit: @SaveEnergy (prime debut reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/177121#reductions/oeis-a337648.R1.H2.R1.lean
-- Credit: @king-p3nguin (initial values, validity and the candidate extension lemmas below)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/194511#proofs/oeis-a337648.R1.H2.R1.H1.lean
-- Credit: @walterreade (split at 300)
-- Source: https://lefttosolve.com/r/141934
-- Credit: @charlesbreeze (adapted bit mask lemmas from the Yellowstone certificate)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/409486

/-!
A fresh locally valid choice extends indefinitely if it has a prime
divisor absent from the preceding value. Multiply that prime
by a sufficiently large prime, then use this prime at the next step.
Conversely the next term of any continuation rules out a last value
dividing a power of its predecessor. We use both tests to verify the
greedy choices and record a small available prime at each debut.
-/

open OMA.S_oeis_a337648

private noncomputable def nextPrime (b : ℕ) : ℕ :=
  Classical.choose (Nat.exists_infinite_primes (b + 1))

private lemma nextPrime_gt (b : ℕ) : b < nextPrime b := by
  have h := (Classical.choose_spec (Nat.exists_infinite_primes (b + 1))).1
  dsimp only [nextPrime]
  omega

private lemma nextPrime_prime (b : ℕ) : (nextPrime b).Prime :=
  (Classical.choose_spec (Nat.exists_infinite_primes (b + 1))).2

private noncomputable def primeChain (start : ℕ) : ℕ → ℕ
  | 0 => nextPrime start
  | t + 1 => nextPrime (primeChain start t)

private lemma primeChain_prime (start t : ℕ) : (primeChain start t).Prime := by
  cases t with
  | zero => exact nextPrime_prime start
  | succ t => exact nextPrime_prime (primeChain start t)

private lemma primeChain_gt_start (start t : ℕ) : start < primeChain start t := by
  induction t with
  | zero => exact nextPrime_gt start
  | succ t ih => exact ih.trans (nextPrime_gt (primeChain start t))

private lemma primeChain_strictMono (start : ℕ) : StrictMono (primeChain start) :=
  strictMono_nat_of_lt_succ fun t => nextPrime_gt (primeChain start t)

private lemma prime_coprime_of_lt {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hlt : a < p) :
    Nat.Coprime p a :=
  hp.coprime_iff_not_dvd.mpr fun h => by
    have := Nat.le_of_dvd ha h
    omega

private noncomputable def initSeq : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 2 * primeChain 2 0
  | n + 4 => primeChain 2 n * primeChain 2 (n + 1)

private lemma initSeq_pos {n : ℕ} (hn : 1 ≤ n) : 0 < initSeq n := by
  rcases n with _ | _ | _ | _ | k <;> simp only [initSeq]
  · omega
  · decide
  · decide
  · have := (primeChain_prime 2 0).pos; omega
  · exact Nat.mul_pos (primeChain_prime 2 k).pos (primeChain_prime 2 (k + 1)).pos

private lemma initSeq_lt_succ {n : ℕ} (hn : 1 ≤ n) : initSeq n < initSeq (n + 1) := by
  rcases n with _ | _ | _ | _ | k
  · omega
  · decide
  · have h := primeChain_gt_start 2 0; simp only [initSeq]; omega
  · have h0 := primeChain_gt_start 2 0
    have h1 := primeChain_strictMono 2 (Nat.zero_lt_one)
    simp only [initSeq]
    nlinarith
  · have h1 := primeChain_strictMono 2 (Nat.lt_succ_self (k + 1))
    have h2 := (primeChain_prime 2 (k + 1)).pos
    simp only [initSeq]
    exact Nat.mul_lt_mul_of_pos_right (primeChain_strictMono 2 (Nat.lt_succ_self k)) h2 |>.trans_le
      (Nat.mul_le_mul_left _ h1.le)

private lemma initSeq_strictMonoOn : StrictMonoOn initSeq {n | 1 ≤ n} := by
  intro a ha b _ hab
  have hstep : ∀ d, initSeq a < initSeq (a + d + 1) := by
    intro d
    induction d with
    | zero => exact initSeq_lt_succ ha
    | succ d ih => exact ih.trans (initSeq_lt_succ (by omega))
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  simpa [Nat.add_assoc] using hstep d

private lemma initSeq_valid : Valid initSeq := by
  refine ⟨fun n hn => initSeq_pos hn, initSeq_strictMonoOn.injOn, ?_⟩
  intro n hn
  rcases n with _ | _ | _ | _ | _ | k
  · omega
  · omega
  · omega
  · simp only [initSeq]
    refine ⟨?_, Nat.gcd_one_right _⟩
    have h2 : (2 : ℕ) ∣ 2 * primeChain 2 0 := dvd_mul_right 2 _
    have h2' : (2 : ℕ) ∣ Nat.gcd (2 * primeChain 2 0) 2 := Nat.dvd_gcd h2 dvd_rfl
    exact Nat.lt_of_lt_of_le (by decide) (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by decide)) h2')
  · simp only [initSeq]
    refine ⟨?_, ?_⟩
    · have hp := primeChain_prime 2 0
      have hd : primeChain 2 0 ∣ Nat.gcd (primeChain 2 0 * primeChain 2 1) (2 * primeChain 2 0) :=
        Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_left _ _)
      have hpos := Nat.gcd_pos_of_pos_left (2 * primeChain 2 0)
        (Nat.mul_pos hp.pos (primeChain_prime 2 1).pos)
      exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hpos hd)
    · have h0 := primeChain_gt_start 2 0
      have h1 := primeChain_gt_start 2 1
      exact (prime_coprime_of_lt (primeChain_prime 2 0) (by decide) h0).mul_left
        (prime_coprime_of_lt (primeChain_prime 2 1) (by decide) h1)
  · simp only [initSeq]
    refine ⟨?_, ?_⟩
    · have hp := primeChain_prime 2 (k + 1)
      have hd : primeChain 2 (k + 1) ∣
          Nat.gcd (primeChain 2 (k + 1) * primeChain 2 (k + 2)) (primeChain 2 k * primeChain 2 (k + 1)) :=
        Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_left _ _)
      have hpos := Nat.gcd_pos_of_pos_left (primeChain 2 k * primeChain 2 (k + 1))
        (Nat.mul_pos hp.pos (primeChain_prime 2 (k + 2)).pos)
      exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hpos hd)
    · cases k with
      | zero =>
        have hp1 := primeChain_prime 2 1
        have hp2 := primeChain_prime 2 2
        have h10 := primeChain_strictMono 2 (by omega : 0 < 1)
        have h20 := primeChain_strictMono 2 (by omega : 0 < 2)
        have h2p := prime_coprime_of_lt hp1 (by decide) (primeChain_gt_start 2 1)
        have h2q := prime_coprime_of_lt hp2 (by decide) (primeChain_gt_start 2 2)
        have h0p := prime_coprime_of_lt hp1 (primeChain_prime 2 0).pos h10
        have h0q := prime_coprime_of_lt hp2 (primeChain_prime 2 0).pos h20
        exact (h2p.mul_right h0p).mul_left (h2q.mul_right h0q)
      | succ k' =>
        have hp1 := primeChain_prime 2 (k' + 2)
        have hp2 := primeChain_prime 2 (k' + 3)
        have pos0 := (primeChain_prime 2 k').pos
        have pos1 := (primeChain_prime 2 (k' + 1)).pos
        have c1a := prime_coprime_of_lt hp1 pos0 (primeChain_strictMono 2 (by omega))
        have c1b := prime_coprime_of_lt hp1 pos1 (primeChain_strictMono 2 (by omega))
        have c2a := prime_coprime_of_lt hp2 pos0 (primeChain_strictMono 2 (by omega))
        have c2b := prime_coprime_of_lt hp2 pos1 (primeChain_strictMono 2 (by omega))
        exact (c1a.mul_right c1b).mul_left (c2a.mul_right c2b)

private lemma terms_length (k : ℕ) : (terms k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private lemma terms_getD_succ_last (k : ℕ) :
    (terms (k + 1)).getD k 0 = sInf {m : ℕ | Extendable (terms k ++ [m])} := by
  rw [terms, List.getD_eq_getElem?_getD, List.getElem?_append_right]
  · simp [terms_length k]
  · simp [terms_length k]

private lemma terms_getD_le {k m i : ℕ} (hkm : k ≤ m) (hi : i < k) :
    (terms m).getD i 0 = (terms k).getD i 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases heq : k = m + 1
    · subst heq; rfl
    · have hkm' : k ≤ m := by omega
      rw [terms, List.getD_eq_getElem?_getD, List.getElem?_append_left]
      · exact ih hkm'
      · rw [terms_length]; omega

private lemma terms_getD_eq_A336957 {k i : ℕ} (hi : i < k) :
    (terms k).getD i 0 = A336957 (i + 1) := by
  rw [A336957, show i + 1 - 1 = i by omega]
  exact terms_getD_le (Nat.succ_le_of_lt hi) (Nat.lt_succ_self i)

private lemma A336957_succ_eq_sInf (k : ℕ) :
    A336957 (k + 1) = sInf {m : ℕ | Extendable (terms k ++ [m])} := by
  rw [A336957, show k + 1 - 1 = k by omega, terms_getD_succ_last]

private lemma terms_extendable (k : ℕ) : Extendable (terms k) := by
  induction k with
  | zero =>
    refine ⟨initSeq, initSeq_valid, ?_⟩
    intro i hi
    simp [terms] at hi
  | succ k ih =>
    obtain ⟨f, hf_valid, hf_eq⟩ := ih
    have hne : {m : ℕ | Extendable (terms k ++ [m])}.Nonempty := by
      refine ⟨f (k + 1), f, hf_valid, ?_⟩
      intro i hi
      rw [List.length_append, List.length_singleton, terms_length] at hi
      by_cases hik : i < k
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [terms_length]; exact hik)]
        exact hf_eq i (by rw [terms_length]; exact hik)
      · have hik_eq : i = k := by omega
        subst hik_eq
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [terms_length])]
        simp [terms_length]
    rw [terms]
    exact Nat.sInf_mem hne

private lemma A336957_valid : Valid A336957 := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨f, hf_valid, hf_eq⟩ := terms_extendable n
    have hfn : f n = A336957 n := by
      have := hf_eq (n - 1) (by rw [terms_length]; omega)
      rw [terms_getD_eq_A336957 (by omega), show n - 1 + 1 = n by omega] at this
      exact this
    rw [← hfn]
    exact hf_valid.1 n hn
  · intro i hi j hj hij
    have hi1 : 1 ≤ i := hi
    have hj1 : 1 ≤ j := hj
    obtain ⟨f, hf_valid, hf_eq⟩ := terms_extendable (max i j)
    have hfi : f i = A336957 i := by
      have := hf_eq (i - 1) (by rw [terms_length]; omega)
      rw [terms_getD_eq_A336957 (by omega), show i - 1 + 1 = i by omega] at this
      exact this
    have hfj : f j = A336957 j := by
      have := hf_eq (j - 1) (by rw [terms_length]; omega)
      rw [terms_getD_eq_A336957 (by omega), show j - 1 + 1 = j by omega] at this
      exact this
    exact hf_valid.2.1 hi hj (by rw [hfi, hfj]; exact hij)
  · intro n hn
    obtain ⟨f, hf_valid, hf_eq⟩ := terms_extendable n
    have hfn : f n = A336957 n := by
      have := hf_eq (n - 1) (by rw [terms_length]; omega)
      rw [terms_getD_eq_A336957 (by omega), show n - 1 + 1 = n by omega] at this
      exact this
    have hfn1 : f (n - 1) = A336957 (n - 1) := by
      have := hf_eq (n - 2) (by rw [terms_length]; omega)
      rw [terms_getD_eq_A336957 (by omega), show n - 2 + 1 = n - 1 by omega] at this
      exact this
    have hfn2 : f (n - 2) = A336957 (n - 2) := by
      have := hf_eq (n - 3) (by rw [terms_length]; omega)
      rw [terms_getD_eq_A336957 (by omega), show n - 3 + 1 = n - 2 by omega] at this
      exact this
    rw [← hfn, ← hfn1, ← hfn2]
    exact hf_valid.2.2 n hn

private lemma A336957_one : A336957 1 = 1 := by
  have hge : 1 ≤ A336957 1 := A336957_valid.1 1 le_rfl
  have hmem : Extendable (terms 0 ++ [1]) := by
    refine ⟨initSeq, initSeq_valid, ?_⟩
    intro i hi
    simp only [terms, List.nil_append, List.length_singleton] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    rfl
  have hle : A336957 1 ≤ 1 := by
    rw [A336957_succ_eq_sInf]
    exact Nat.sInf_le hmem
  omega

private lemma A336957_two : A336957 2 = 2 := by
  have hge1 : 1 ≤ A336957 2 := A336957_valid.1 2 (by omega)
  have hne1 : A336957 2 ≠ 1 := by
    intro h
    have heq := A336957_valid.2.1 (by omega : 1 ≤ 2) (by omega : 1 ≤ 1) (h.trans A336957_one.symm)
    omega
  have hmem : Extendable (terms 1 ++ [2]) := by
    refine ⟨initSeq, initSeq_valid, ?_⟩
    intro i hi
    rw [List.length_append, List.length_singleton, terms_length] at hi
    rcases i with _ | _ | k
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [terms_length]; omega),
        ← List.getD_eq_getElem?_getD, terms_getD_eq_A336957 (by omega : 0 < 1), A336957_one]
      rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [terms_length])]
      simp [terms_length, initSeq]
    · omega
  have hle : A336957 2 ≤ 2 := by
    rw [A336957_succ_eq_sInf]
    exact Nat.sInf_le hmem
  omega

private lemma A336957_has_new_prime (k : ℕ) (hk : 1 ≤ k) :
    ∃ q : ℕ, q.Prime ∧ q ∣ A336957 (k + 1) ∧ ¬ q ∣ A336957 k := by
  obtain ⟨f, hf_valid, hf_eq⟩ := terms_extendable (k + 1)
  have hfk : f k = A336957 k := by
    have := hf_eq (k - 1) (by rw [terms_length]; omega)
    rw [terms_getD_eq_A336957 (by omega), show k - 1 + 1 = k by omega] at this
    exact this
  have hfk1 : f (k + 1) = A336957 (k + 1) := by
    have := hf_eq k (by rw [terms_length]; omega)
    rw [terms_getD_eq_A336957 (by omega)] at this
    exact this
  have hstep := hf_valid.2.2 (k + 2) (by omega)
  have hgcd_gt : 1 < Nat.gcd (f (k + 2)) (f (k + 1)) := by
    simpa [Nat.add_sub_cancel] using hstep.1
  have hgcd_eq : Nat.gcd (f (k + 2)) (f k) = 1 := by
    simpa [show k + 2 - 2 = k by omega] using hstep.2
  set g := Nat.gcd (f (k + 2)) (f (k + 1))
  have hg_ne1 : g ≠ 1 := by omega
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hg_ne1
  refine ⟨q, hq_prime, ?_, ?_⟩
  · rw [← hfk1]
    exact hq_dvd.trans (Nat.gcd_dvd_right _ _)
  · intro hdvd
    rw [← hfk] at hdvd
    have hq_f2 : q ∣ f (k + 2) := hq_dvd.trans (Nat.gcd_dvd_left _ _)
    have hq_gcd : q ∣ Nat.gcd (f (k + 2)) (f k) := Nat.dvd_gcd hq_f2 hdvd
    rw [hgcd_eq] at hq_gcd
    exact hq_prime.not_dvd_one hq_gcd

private lemma A336957_le_candidate {k m q : ℕ} (hk : 2 ≤ k) (hm_pos : 0 < m)
    (hm_unused : ∀ j, 1 ≤ j → j ≤ k → A336957 j ≠ m)
    (hm_gcd1 : 1 < Nat.gcd m (A336957 k))
    (hm_gcd2 : Nat.gcd m (A336957 (k - 1)) = 1)
    (hq_prime : q.Prime) (hq_m : q ∣ m) (hq_k : ¬ q ∣ A336957 k) :
    A336957 (k + 1) ≤ m := by
  rw [A336957_succ_eq_sInf]
  apply Nat.sInf_le
  let M : ℕ := max m ((Finset.Icc 1 k).sup A336957)
  let P := primeChain M
  let g : ℕ → ℕ := fun i =>
    if i ≤ k then A336957 i
    else if i = k + 1 then m
    else if i = k + 2 then q * P 0
    else P (i - (k + 3)) * P (i - (k + 2))
  have hA_le_M : ∀ j, 1 ≤ j → j ≤ k → A336957 j ≤ M := fun j hj1 hjk =>
    le_trans (Finset.le_sup (Finset.mem_Icc.mpr ⟨hj1, hjk⟩)) (le_max_right _ _)
  have hm_le_M : m ≤ M := le_max_left _ _
  have hq_le_M : q ≤ M := (Nat.le_of_dvd hm_pos hq_m).trans hm_le_M
  have hP_prime : ∀ t, (P t).Prime := primeChain_prime M
  have hP_gt_M : ∀ t, M < P t := primeChain_gt_start M
  have hP_mono : StrictMono P := primeChain_strictMono M
  have hq_lt_P : ∀ t, q < P t := fun t => hq_le_M.trans_lt (hP_gt_M t)
  have hm_lt_P : ∀ t, m < P t := fun t => hm_le_M.trans_lt (hP_gt_M t)
  have hg_pos : ∀ i, 1 ≤ i → 0 < g i := by
    intro i hi
    simp only [g]
    split_ifs with h1 h2 h3
    · exact A336957_valid.1 i hi
    · exact hm_pos
    · exact Nat.mul_pos hq_prime.pos (hP_prime 0).pos
    · exact Nat.mul_pos (hP_prime _).pos (hP_prime _).pos
  have hg_gt_M : ∀ i, k + 2 ≤ i → M < g i := by
    intro i hi
    simp only [g]
    split_ifs with h1 h2 h3
    · omega
    · omega
    · have := hP_gt_M 0
      have := hq_prime.two_le
      nlinarith
    · have := hP_gt_M (i - (k + 3))
      have := (hP_prime (i - (k + 2))).two_le
      nlinarith
  have hg_mono_tail : ∀ a b, k + 2 ≤ a → a < b → g a < g b := by
    intro a b ha hab
    have hstep : ∀ c, k + 2 ≤ c → g c < g (c + 1) := by
      intro c hc
      by_cases hc2 : c = k + 2
      · subst hc2
        simp only [g, if_neg (by omega : ¬ k + 2 ≤ k), if_neg (by omega : k + 2 ≠ k + 1),
          if_neg (by omega : ¬ k + 2 + 1 ≤ k), if_neg (by omega : k + 2 + 1 ≠ k + 1),
          if_neg (by omega : k + 2 + 1 ≠ k + 2)]
        have hqP1 : q < P 1 := hq_lt_P 1
        have hP0pos : 0 < P 0 := (hP_prime 0).pos
        rw [show k + 2 + 1 - (k + 3) = 0 by omega, show k + 2 + 1 - (k + 2) = 1 by omega]
        simp only [↓reduceIte]
        exact (Nat.mul_lt_mul_of_pos_right hqP1 hP0pos).trans_eq (Nat.mul_comm _ _)
      · simp only [g, if_neg (by omega : ¬ c ≤ k), if_neg (by omega : c ≠ k + 1), if_neg hc2,
          if_neg (by omega : ¬ c + 1 ≤ k), if_neg (by omega : c + 1 ≠ k + 1),
          if_neg (by omega : c + 1 ≠ k + 2)]
        have heq1 : c + 1 - (k + 3) = c - (k + 2) := by omega
        have heq2 : c + 1 - (k + 2) = c - (k + 2) + 1 := by omega
        have hlt1 : P (c - (k + 3)) < P (c - (k + 2)) := hP_mono (by omega)
        have hlt2 : P (c - (k + 2)) < P (c - (k + 2) + 1) := hP_mono (by omega)
        have hppos : 0 < P (c - (k + 2)) := (hP_prime _).pos
        rw [heq1, heq2]
        exact (Nat.mul_lt_mul_of_pos_right hlt1 hppos).trans
          (Nat.mul_lt_mul_of_pos_left hlt2 hppos)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    induction d with
    | zero => simpa using hstep a ha
    | succ d ih =>
      have h1 := ih (by omega)
      have h2 := hstep (a + d + 1) (by omega)
      simpa [Nat.add_assoc] using h1.trans h2
  have hg_inj : Set.InjOn g {i | 1 ≤ i} := by
    have hlt_contra : ∀ x y, 1 ≤ x → 1 ≤ y → g x = g y → x < y → False := by
      intro x y hx hy heq hlt
      by_cases hy1 : y ≤ k
      · have hx1 : x ≤ k := by omega
        simp only [g, if_pos hx1, if_pos hy1] at heq
        exact hlt.ne (A336957_valid.2.1 hx hy heq)
      · by_cases hy2 : y = k + 1
        · subst hy2
          have hx1 : x ≤ k := by omega
          simp only [g, if_pos hx1, if_neg (by omega : ¬ k + 1 ≤ k), ↓reduceIte] at heq
          exact hm_unused x hx hx1 heq
        · have hy3 : k + 2 ≤ y := by omega
          by_cases hx3 : k + 2 ≤ x
          · exact absurd heq (hg_mono_tail x y hx3 hlt).ne
          · have hgx : g x ≤ M := by
              simp only [g]
              split_ifs with h1 h2
              · exact hA_le_M x hx h1
              · exact hm_le_M
              · omega
              · omega
            have hgy : M < g y := hg_gt_M y hy3
            omega
    intro a ha b hb heq
    rcases lt_trichotomy a b with hlt | rfl | hlt
    · exact False.elim (hlt_contra a b ha hb heq hlt)
    · rfl
    · exact False.elim (hlt_contra b a hb ha heq.symm hlt)
  refine ⟨g, ⟨hg_pos, hg_inj, ?_⟩, ?_⟩
  · intro i hi
    by_cases h1 : i ≤ k
    · have hi1 : i - 1 ≤ k := by omega
      have hi2 : i - 2 ≤ k := by omega
      simp only [g, if_pos h1, if_pos hi1, if_pos hi2]
      exact A336957_valid.2.2 i hi
    · by_cases h2 : i = k + 1
      · subst h2
        simp only [g, if_neg (by omega : ¬ k + 1 ≤ k),
          if_pos (by omega : k + 1 - 1 ≤ k), if_pos (by omega : k + 1 - 2 ≤ k)]
        rw [show k + 1 - 1 = k by omega]
        exact ⟨hm_gcd1, hm_gcd2⟩
      · by_cases h3 : i = k + 2
        · subst h3
          simp only [g, if_neg (by omega : ¬ k + 2 ≤ k), if_neg (by omega : k + 2 ≠ k + 1),
            if_neg (by omega : ¬ k + 2 - 1 ≤ k), if_pos (by omega : k + 2 - 1 = k + 1),
            if_pos (by omega : k + 2 - 2 ≤ k)]
          rw [show k + 2 - 2 = k by omega]
          refine ⟨?_, ?_⟩
          · have hd : q ∣ Nat.gcd (q * P 0) m := Nat.dvd_gcd (dvd_mul_right _ _) hq_m
            have hpos := Nat.gcd_pos_of_pos_right (q * P 0) hm_pos
            exact lt_of_lt_of_le hq_prime.one_lt (Nat.le_of_dvd hpos hd)
          · have hAk_pos := A336957_valid.1 k (by omega)
            have hAk_lt := (hA_le_M k (by omega) le_rfl).trans_lt (hP_gt_M 0)
            have cq : Nat.Coprime q (A336957 k) := hq_prime.coprime_iff_not_dvd.mpr hq_k
            have cP : Nat.Coprime (P 0) (A336957 k) :=
              prime_coprime_of_lt (hP_prime 0) hAk_pos hAk_lt
            exact cq.mul_left cP
        · by_cases h4 : i = k + 3
          · subst h4
            simp only [g, if_neg (by omega : ¬ k + 3 ≤ k), if_neg (by omega : k + 3 ≠ k + 1),
              if_neg (by omega : k + 3 ≠ k + 2),
              if_neg (by omega : ¬ k + 3 - 1 ≤ k), if_neg (by omega : k + 3 - 1 ≠ k + 1),
              if_pos (by omega : k + 3 - 1 = k + 2),
              if_neg (by omega : ¬ k + 3 - 2 ≤ k), if_pos (by omega : k + 3 - 2 = k + 1)]
            rw [show k + 3 - (k + 3) = 0 by omega, show k + 3 - (k + 2) = 1 by omega]
            refine ⟨?_, ?_⟩
            · have hd : P 0 ∣ Nat.gcd (P 0 * P 1) (q * P 0) :=
                Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_left _ _)
              have hpos := Nat.gcd_pos_of_pos_left (q * P 0)
                (Nat.mul_pos (hP_prime 0).pos (hP_prime 1).pos)
              exact lt_of_lt_of_le (hP_prime 0).one_lt (Nat.le_of_dvd hpos hd)
            · exact (prime_coprime_of_lt (hP_prime 0) hm_pos (hm_lt_P 0)).mul_left
                (prime_coprime_of_lt (hP_prime 1) hm_pos (hm_lt_P 1))
          · have hi4 : k + 4 ≤ i := by omega
            have hi1_ge : k + 3 ≤ i - 1 := by omega
            have hi2_ge : k + 2 ≤ i - 2 := by omega
            simp only [g, if_neg (by omega : ¬ i ≤ k), if_neg (by omega : i ≠ k + 1),
              if_neg (by omega : i ≠ k + 2),
              if_neg (by omega : ¬ i - 1 ≤ k), if_neg (by omega : i - 1 ≠ k + 1),
              if_neg (by omega : i - 1 ≠ k + 2)]
            have heq1 : i - 1 - (k + 2) = i - (k + 3) := by omega
            refine ⟨?_, ?_⟩
            · have hd : P (i - (k + 3)) ∣
                  Nat.gcd (P (i - (k + 3)) * P (i - (k + 2))) (P (i - 1 - (k + 3)) * P (i - 1 - (k + 2))) := by
                rw [heq1]
                exact Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_left _ _)
              have hpos := Nat.gcd_pos_of_pos_left (P (i - 1 - (k + 3)) * P (i - 1 - (k + 2)))
                (Nat.mul_pos (hP_prime (i - (k + 3))).pos (hP_prime (i - (k + 2))).pos)
              exact lt_of_lt_of_le (hP_prime (i - (k + 3))).one_lt (Nat.le_of_dvd hpos hd)
            · by_cases h5 : i - 2 = k + 2
              · simp only [if_neg (by omega : ¬ i - 2 ≤ k), if_neg (by omega : i - 2 ≠ k + 1),
                  if_pos h5]
                have hlt1 : q < P (i - (k + 3)) := hq_lt_P _
                have hlt2 : q < P (i - (k + 2)) := hq_lt_P _
                have hlt3 : P 0 < P (i - (k + 3)) := hP_mono (by omega)
                have hlt4 : P 0 < P (i - (k + 2)) := hP_mono (by omega)
                have c1 := (prime_coprime_of_lt (hP_prime (i - (k + 3))) hq_prime.pos hlt1).mul_right
                  (prime_coprime_of_lt (hP_prime (i - (k + 3))) (hP_prime 0).pos hlt3)
                have c2 := (prime_coprime_of_lt (hP_prime (i - (k + 2))) hq_prime.pos hlt2).mul_right
                  (prime_coprime_of_lt (hP_prime (i - (k + 2))) (hP_prime 0).pos hlt4)
                exact c1.mul_left c2
              · have hi2_ge3 : k + 3 ≤ i - 2 := by omega
                simp only [if_neg (by omega : ¬ i - 2 ≤ k), if_neg (by omega : i - 2 ≠ k + 1),
                  if_neg h5]
                have posA := (hP_prime (i - 2 - (k + 3))).pos
                have posB := (hP_prime (i - 2 - (k + 2))).pos
                have c1 := (prime_coprime_of_lt (hP_prime (i - (k + 3))) posA (hP_mono (by omega))).mul_right
                  (prime_coprime_of_lt (hP_prime (i - (k + 3))) posB (hP_mono (by omega)))
                have c2 := (prime_coprime_of_lt (hP_prime (i - (k + 2))) posA (hP_mono (by omega))).mul_right
                  (prime_coprime_of_lt (hP_prime (i - (k + 2))) posB (hP_mono (by omega)))
                exact c1.mul_left c2
  · intro i hi
    rw [List.length_append, List.length_singleton, terms_length] at hi
    by_cases hik : i < k
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [terms_length]; exact hik),
        ← List.getD_eq_getElem?_getD, terms_getD_eq_A336957 hik]
      simp only [g, if_pos (by omega : i + 1 ≤ k)]
    · have hik_eq : i = k := by omega
      rw [hik_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [terms_length])]
      simp only [terms_length, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      simp only [g, if_neg (by omega : ¬ k + 1 ≤ k), ↓reduceIte]

private def periodic (p n : ℕ) : ℕ := (2^(p*n)-1)/(2^p-1)

private def marked (u x : ℕ) : ℕ :=
  u.primeFactorsList.foldr (fun p b => periodic p (x / p + 1) ||| b) 0

private lemma period_eq {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (2^p - 1) * periodic p n = 2^(p*n) - 1 := by
  have h : 1 < 2^p := Nat.one_lt_two_pow hp.ne'
  induction n with
  | zero => simp [periodic]
  | succ n ih =>
    have aux : 2^(p*(n+1)) - 1 = (2^p - 1) * (2^p * periodic p n + 1) := by
      rw [Nat.mul_succ, pow_add, mul_add, mul_one, mul_left_comm, ih]
      have h' : 0 < 2^(p*n) := Nat.two_pow_pos _
      have hx := Nat.sub_add_cancel (show 1 ≤ 2^(p*n) by omega)
      have hxx := congrArg (fun z : ℕ => 2^p * z) hx
      simp only [mul_add, mul_one] at hxx
      rw [mul_comm (2^(p*n))]
      omega
    unfold periodic at *
    rw [aux, Nat.mul_div_cancel_left _ (by omega)]

private lemma period_bit {p : ℕ} (hp : 0 < p) (n i : ℕ) (hi : i < p*n) :
    (periodic p n).testBit i = true ↔ p ∣ i := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    have h : 1 < 2^p := Nat.one_lt_two_pow hp.ne'
    have step : periodic p (n+1) = 2^p * periodic p n + 1 := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^p-1 by omega)
      rw [period_eq hp, Nat.mul_succ, pow_add, mul_add, mul_one, mul_left_comm, period_eq hp]
      have h' : 0 < 2^(p*n) := Nat.two_pow_pos _
      have hx := Nat.sub_add_cancel (show 1 ≤ 2^(p*n) by omega)
      have hxx := congrArg (fun z : ℕ => 2^p * z) hx
      simp only [mul_add, mul_one] at hxx
      rw [mul_comm (2^(p*n))]
      omega
    rw [step, Nat.testBit_two_pow_mul_add _ h i]
    split
    next hl =>
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      exact ⟨fun e => e ▸ dvd_zero _, fun hd => by
        by_contra hn
        exact (Nat.not_le_of_gt hl) (Nat.le_of_dvd (by omega) hd)⟩
    next hn =>
      rw [Nat.mul_succ] at hi
      rw [ih (i-p) (by omega)]
      exact (Nat.dvd_sub_iff_left (show p ≤ i by omega) (dvd_refl p))

private lemma fold_bit (l : List ℕ) (pos : ∀ p ∈ l, 0 < p)
    (i x : ℕ) (hx : i < x) :
    (l.foldr (fun p b => periodic p (x/p+1) ||| b) 0).testBit i = true ↔
    ∃ p ∈ l, p ∣ i := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := pos p (by simp)
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true,
      period_bit hp _ _ (hx.trans (Nat.lt_mul_div_succ x hp)),
      ih (fun q h => pos q (by simp [h])), List.mem_cons]
    constructor
    · rintro (e|⟨q,h,d⟩)
      · exact ⟨p, Or.inl rfl, e⟩
      · exact ⟨q, Or.inr h, d⟩
    · rintro ⟨q,rfl|h,d⟩
      · exact Or.inl d
      · exact Or.inr ⟨q,h,d⟩

private lemma marked_bit {u i x : ℕ} (hu : 0 < u) (hi : i < x) :
    (marked u x).testBit i = true ↔ 1 < u.gcd i := by
  unfold marked
  rw [fold_bit _ (fun _ h => Nat.pos_of_mem_primeFactorsList h) _ _ hi]
  constructor
  · rintro ⟨q,h,d⟩
    have ⟨hq,hd⟩ := (Nat.mem_primeFactorsList hu.ne').mp h
    exact hq.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left i hu) (Nat.dvd_gcd hd d))
  · intro h
    obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd (show u.gcd i ≠ 1 by omega)
    exact ⟨q,(Nat.mem_primeFactorsList hu.ne').mpr ⟨hq, dvd_trans d (Nat.gcd_dvd_left u i)⟩,
      dvd_trans d (Nat.gcd_dvd_right u i)⟩

-- Proposed smaller values y with y dividing v^12 cannot extend the prefix.
private def powers (v : ℕ) (ys : List ℕ) : ℕ :=
  ys.foldr (fun y s => if v^12 % y == 0 then 2^y ||| s else s) 0

private def stepOK (u v s P x : ℕ) (ys : List ℕ) : Bool :=
  let bad := s ||| marked u x ||| powers v ys
  let w := x / (x.gcd (v^12))
  0 < x && !(s.testBit x) && 1 < v.gcd x && u.gcd x == 1 &&
    1 < w && w.gcd v == 1 &&
    ((marked v x &&& (2^x - 1)) ||| bad == bad) &&
    ((v % 2 == 0 && u % 2 != 0) || (v % 3 == 0 && u % 3 != 0) || (7 * P) % x == 0)

private def replay : List (ℕ × List ℕ) → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _, P => P % (Nat.factorial 300) == 0
  | (x,ys) :: xs, u, v, s, P =>
    stepOK u v s P x ys && replay xs v x (s ||| 2^x) (P*x)

private lemma powers_sound {v y : ℕ} (ys : List ℕ) (h : (powers v ys).testBit y = true) :
    y ∣ v^12 := by
  unfold powers at h
  induction ys with
  | nil => simp at h
  | cons z ys ih =>
    rw [List.foldr_cons] at h
    split at h
    next hz =>
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
      rcases h with rfl | h
      · exact Nat.dvd_of_mod_eq_zero (eq_of_beq hz)
      · exact ih h
    next => exact ih h

private def Seen (s k : ℕ) : Prop :=
  ∀ z : ℕ, s.testBit z = true ↔ z = 0 ∨ ∃ j, 1 ≤ j ∧ j ≤ k ∧ A336957 j = z

private lemma seen_add {k s x : ℕ} (h : Seen s k) (hx : A336957 (k+1) = x) :
    Seen (s ||| 2^x) (k+1) := by
  intro z
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, h]
  constructor
  · rintro ((e | ⟨j,hj,hk,e⟩) | e)
    · exact Or.inl e
    · exact Or.inr ⟨j,hj,by omega,e⟩
    · exact Or.inr ⟨k+1,by omega,le_rfl,hx.trans e⟩
  · rintro (e | ⟨j,hj,hk,e⟩)
    · exact Or.inl (Or.inl e)
    by_cases hle : j ≤ k
    · exact Or.inl (Or.inr ⟨j,hj,hle,e⟩)
    · have : j = k+1 := by omega
      subst j
      exact Or.inr (hx.symm.trans e)

private lemma initial_seen : Seen 7 2 := by
  intro z
  change (1 ||| 2^1 ||| 2^2 : ℕ).testBit z = true ↔ _
  simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor
  · rintro ((e | e) | e)
    · exact Or.inl e
    · exact Or.inr ⟨1,le_rfl,by decide,A336957_one.trans e⟩
    · exact Or.inr ⟨2,by decide,le_rfl,A336957_two.trans e⟩
  · rintro (e | ⟨j,hj,hk,e⟩)
    · exact Or.inl (Or.inl e)
    interval_cases j
    · exact Or.inl (Or.inr (A336957_one.symm.trans e))
    · exact Or.inr (A336957_two.symm.trans e)

private lemma greedy {k u v s P x : ℕ} {ys : List ℕ}
    (hk : 2 ≤ k) (hu : A336957 (k-1) = u) (hv : A336957 k = v)
    (seen : Seen s k) (ok : stepOK u v s P x ys = true) : A336957 (k+1) = x := by
  subst u v
  simp only [stepOK, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at ok
  rcases ok with ⟨⟨⟨⟨⟨⟨⟨hx,fresh⟩,near⟩,far⟩,large⟩,cop⟩,mask⟩,_⟩
  have upper : A336957 (k+1) ≤ x := by
    obtain ⟨q, prime, hq⟩ := Nat.exists_prime_and_dvd (ne_of_gt large)
    refine A336957_le_candidate hk hx ?_ (by rwa [Nat.gcd_comm]) (by rwa [Nat.gcd_comm])
      prime (dvd_trans hq (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))) ?_
    · intro j hj hjk he
      exact (Bool.eq_false_iff.mp fresh) ((seen x).mpr (.inr ⟨j,hj,hjk,he⟩))
    · intro h
      have d := Nat.dvd_gcd hq h
      rw [cop] at d
      exact prime.not_dvd_one d
  apply le_antisymm upper
  by_contra! lt
  let y := A336957 (k+1)
  have pos := A336957_valid.1 (k+1) (by omega)
  have used : s.testBit y = false := by
    rw [Bool.eq_false_iff, ne_eq, seen]
    rintro (e | ⟨j,hj,hjk,e⟩)
    · exact (ne_of_gt pos) e
    · have := A336957_valid.2.1 (show 1 ≤ j from hj) (show 1 ≤ k+1 by omega) e
      omega
  have adj := A336957_valid.2.2 (k+1) (by omega)
  rw [show k+1-1 = k by omega, show k+1-2 = k-1 by omega,
    Nat.gcd_comm y, Nat.gcd_comm y] at adj
  have one := (marked_bit (A336957_valid.1 k (by omega)) lt).mpr adj.1
  have two : (marked (A336957 (k-1)) x).testBit y = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact (ne_of_gt ((marked_bit (A336957_valid.1 (k-1) (by omega)) lt).mp h)) adj.2
  have three : (powers (A336957 k) ys).testBit y = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨q,hq,d,nd⟩ := A336957_has_new_prime k (by omega)
    exact nd (hq.dvd_of_dvd_pow (dvd_trans d (powers_sound ys h)))
  have bit := congrArg (fun z : ℕ => z.testBit y) mask
  change (marked (A336957 k) x).testBit y = true at one
  have cut : y < x := lt
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one, one, used, two,
    three, decide_eq_true cut] at bit
  contradiction

set_option maxRecDepth 8192 in
private def certificate : List (ℕ × List ℕ) :=
  [(6,[4]), (15,[3,9]), (35,[5,25]), (14,[7]), (12,[4,8]), (33,[3,9,27]),
    (55,[11]), (10,[5]), (18,[4,8,16]), (21,[3,9]), (77,[7,49]), (22,[11]),
    (20,[4,8,16]), (45,[5,25]), (39,[3,9,27]), (26,[13]), (28,[4,8,16]), (63,[7,49]),
    (51,[3,9,27]), (34,[17]), (38,[4,8,16,32]), (57,[19]), (69,[3,9,27]), (46,[23]),
    (40,[4,8,16,32]), (65,[5,25]), (91,[13]), (42,[7]), (30,[3,4,8,9,16,24,27]), (85,[5,25]),
    (119,[17]), (56,[7,49]), (24,[4,8,16]), (75,[3,9,27]), (95,[5,25]), (76,[19]),
    (36,[4,8,16,32]), (87,[3,9,27,81]), (145,[29]), (50,[5,25]), (44,[4,8,16,32]), (99,[11]),
    (93,[3,9,27,81]), (62,[31]), (52,[4,8,16,32]), (117,[13]), (105,[3,9,27,81]), (70,[5,7,25,49]),
    (58,[4,8,16,32]), (261,[29]), (111,[3,9,27,81]), (74,[37]), (68,[4,8,16,32,64]), (153,[17]),
    (123,[3,9,27,81]), (82,[41]), (80,[4,8,16,32,64]), (115,[5,25]), (161,[23]), (84,[7,49]),
    (60,[3,4,8,9,16,27,32,48,54]), (155,[5,25,125]), (217,[31]), (98,[7,49]), (48,[4,8,16,32]), (129,[3,9,27,81]),
    (215,[43]), (100,[5,25]), (54,[4,8,16,32]), (141,[3,9,27,81]), (235,[47]), (110,[5,25]),
    (66,[4,8,11,16,32,64]), (147,[3,9,27,81]), (133,[7,49]), (152,[19]), (72,[4,8,16,32,64]), (135,[3,9,27,81]),
    (175,[5,25,125]), (112,[7,49]), (78,[4,8,16,32,64]), (143,[3,9,13,27,81]), (187,[11,121]), (102,[17]),
    (86,[3,4,8,9,16,27,32,64,81]), (301,[43]), (189,[7,49]), (90,[3,9,27,81]), (88,[4,5,8,16,25,32,64]), (209,[11,121]),
    (171,[19]), (96,[3,9,27,81]), (92,[4,8,16,32,64]), (253,[23]), (165,[11,121]), (108,[3,5,9,25,27,81]),
    (94,[4,8,16,32,64]), (329,[47]), (203,[7,49]), (116,[29]), (104,[4,8,16,32,64]), (195,[13,169]),
    (159,[3,5,9,25,27,81,125]), (106,[53]), (118,[4,8,16,32,64]), (177,[59]), (183,[3,9,27,81]), (122,[61]),
    (124,[4,8,16,32,64]), (279,[31]), (201,[3,9,27,81]), (134,[67]), (130,[4,8,16,32,64,128]), (185,[5,13,25,125,169]),
    (259,[37]), (126,[7,49]), (114,[3,4,8,9,16,27,32,64,81]), (247,[19]), (221,[13,169]), (136,[17]),
    (120,[4,8,16,32,64]), (205,[3,5,9,25,27,81,125]), (287,[41]), (154,[7,49]), (132,[4,8,11,16,32,64,121,128]), (207,[3,9,27,81]),
    (299,[23]), (182,[13,169]), (140,[4,7,8,16,32,49,64,128]), (225,[5,25,125]), (213,[3,9,27,81]), (142,[71]),
    (146,[4,8,16,32,64,128]), (219,[73]), (231,[3,9,27,81]), (176,[7,11,49,121]), (148,[4,8,16,32,64,128]), (333,[37]),
    (237,[3,9,27,81]), (158,[79]), (160,[4,8,16,32,64,128]), (245,[5,25,125]), (273,[7,49]), (138,[3,9,13,27,81]),
    (164,[4,8,16,23,32,64,128]), (451,[41]), (275,[11,121]), (150,[5,25,125]), (156,[3,4,8,9,16,27,32,64,81,128,144]), (377,[13,169]),
    (319,[29]), (198,[11,121]), (166,[3,4,8,9,16,27,32,64,81,128,144,162]), (415,[83]), (255,[5,25,125]), (144,[3,9,17,27,81]),
    (172,[4,8,16,32,64,128]), (473,[43]), (297,[11,121]), (162,[3,9,27,81]), (170,[4,8,16,32,64,128]), (265,[5,17,25,125]),
    (371,[53]), (168,[7,49]), (174,[3,4,8,9,16,27,32,64,81,128]), (493,[29]), (323,[17,289]), (190,[19]),
    (178,[4,5,8,16,25,32,64,125,128]), (267,[89]), (249,[3,9,27,81,243]), (332,[83]), (184,[4,8,16,32,64,128]), (345,[23]),
    (285,[3,5,9,25,27,81,125,243]), (266,[19]), (188,[4,7,8,16,32,49,64,128]), (423,[47]), (291,[3,9,27,81,243]), (194,[97]),
    (196,[4,8,16,32,64,128]), (315,[7,49]), (295,[3,5,9,25,27,81,125,243]), (236,[59]), (186,[4,8,16,32,64,128]), (303,[3,9,27,31,81,243]),
    (505,[101]), (200,[5,25,125]), (192,[4,8,16,32,64,128]), (309,[3,9,27,81,243]), (515,[103]), (220,[5,25,125]),
    (202,[4,8,11,16,32,64,121,128]), (707,[101]), (357,[7,49,343]), (180,[3,9,17,27,81]), (206,[4,5,8,16,25,32,64,125,128]), (721,[103]),
    (385,[7,49,343]), (230,[5,11,25,121,125]), (204,[4,8,16,23,32,64,128]), (321,[3,9,17,27,81,243,289]), (535,[107]), (250,[5,25,125]),
    (208,[4,8,16,32,64,128]), (351,[13,169]), (327,[3,9,27,81,243]), (218,[109]), (212,[4,8,16,32,64,128]), (477,[53]),
    (339,[3,9,27,81,243]), (226,[113]), (214,[4,8,16,32,64,128]), (749,[107]), (399,[7,49,343]), (216,[3,9,19,27,81]),
    (232,[4,8,16,32,64,128]), (551,[29]), (437,[19,361]), (276,[23]), (210,[3,4,8,9,16,27,32,64,81,128]), (305,[5,7,25,49,125]),
    (671,[61]), (242,[11,121]), (222,[4,8,16,32,64,128]), (369,[3,9,27,37,81,243]), (533,[41]), (260,[13,169]),
    (224,[4,5,8,16,25,32,64,125,128]), (413,[7,49,343]), (531,[59]), (228,[3,9,27,81]), (238,[4,8,16,19,32,64,128]), (391,[7,17,49,289,343]),
    (575,[23,529]), (240,[5,25,125]), (234,[3,4,8,9,16,27,32,64,81,128]), (403,[13,169]), (341,[31]), (264,[11,121]),
    (244,[3,4,8,9,16,27,32,64,81,128,243]), (427,[61]), (441,[7,49,343]), (246,[3,9,27,81,243]), (248,[4,8,16,32,41,64,128]), (527,[31]),
    (425,[17,289]), (270,[5,25,125]), (252,[3,4,8,9,16,27,32,64,81,128,243]), (469,[7,49,343]), (335,[67]), (290,[5,25,125]),
    (254,[4,8,16,29,32,64,128]), (381,[127]), (363,[3,9,27,81,243]), (286,[11,121]), (262,[4,8,13,16,32,64,128,169,256]), (393,[131]),
    (375,[3,9,27,81,243]), (280,[5,25,125]), (268,[4,7,8,16,32,49,64,128,256]), (603,[67]), (387,[3,9,27,81,243]), (344,[43]),
    (272,[4,8,16,32,64,128,256]), (459,[17,289]), (405,[3,9,27,81,243]), (310,[5,25,125]), (274,[4,8,16,31,32,64,128,256]), (411,[137]),
    (417,[3,9,27,81,243]), (278,[139]), (284,[4,8,16,32,64,128,256]), (355,[71]), (325,[5,25,125]), (312,[13,169]),
    (258,[3,4,8,9,16,27,32,64,81,128,243,256]), (731,[43]), (595,[17,289]), (294,[5,7,25,49,125]), (282,[3,4,8,9,16,27,32,64,81,128,243,256]), (517,[47]),
    (407,[11,121]), (296,[37]), (288,[4,8,16,32,64,128,256]), (429,[3,9,27,81,243]), (455,[11,13,121,169]), (320,[5,7,25,49,125]),
    (292,[4,8,16,32,64,128,256]), (511,[73]), (483,[7,49,343]), (300,[3,9,23,27,81,243]), (298,[4,5,8,16,25,32,64,125,128,256]), (1043,[149]),
    (497,[7,49,343]), (426,[71]), (302,[3,4,8,9,16,27,32,64,81,128,243,256]), (755,[151]), (365,[5,25,125]), (438,[73]),
    (304,[3,4,8,9,16,27,32,64,81,128,243,256]), (475,[19,361]), (395,[5,25,125]), (316,[79]), (306,[4,8,16,32,64,128,256]), (435,[3,9,17,27,81,243,289]),
    (445,[5,25,29,125]), (356,[89]), (308,[4,8,16,32,64,128,256]), (495,[7,11,49,121,343]), (447,[3,5,9,25,27,81,125,243]), (596,[149]),
    (314,[4,8,16,32,64,128,256]), (471,[157]), (453,[3,9,27,81,243]), (604,[151]), (322,[4,8,16,32,64,128,256]), (525,[7,23,49,343]),
    (465,[3,5,9,25,27,81,125,243]), (496,[31]), (326,[4,8,16,32,64,128,256]), (489,[163]), (501,[3,9,27,81,243]), (334,[167]),
    (328,[4,8,16,32,64,128,256]), (615,[41]), (485,[3,5,9,25,27,81,125,243]), (388,[97]), (318,[4,8,16,32,64,128,256]), (507,[3,9,27,53,81,243]),
    (481,[13,169]), (370,[37]), (324,[4,5,8,16,25,32,64,125,128,256]), (513,[3,9,27,81,243]), (589,[19,361]), (434,[31]),
    (330,[4,7,8,16,32,49,64,128,256]), (519,[3,5,9,11,25,27,81,121,125,243]), (1211,[173]), (350,[7,49,343]), (338,[4,5,8,16,25,32,64,125,128,256]), (559,[13,169]),
    (645,[43]), (336,[3,5,9,25,27,81,125,243]), (346,[4,7,8,16,32,49,64,128,256,343]), (865,[173]), (545,[5,25,125]), (436,[109]),
    (342,[4,8,16,32,64,128,256]), (537,[3,9,19,27,81,243,361]), (895,[179]), (340,[5,25,125]), (348,[4,8,16,17,32,64,128,256,289]), (543,[3,9,27,29,81,243]),
    (905,[181]), (380,[5,25,125]), (352,[4,8,16,19,32,64,128,256]), (539,[11,121]), (553,[7,49,343]), (474,[79]),
    (354,[3,4,8,9,16,27,32,64,81,128,243,256]), (649,[59]), (583,[11,121]), (424,[53]), (358,[4,8,16,32,64,128,256]), (1253,[179]),
    (567,[7,49,343]), (360,[3,9,27,81,243]), (362,[4,5,8,16,25,32,64,125,128,256]), (1267,[181]), (581,[7,49,343]), (498,[83]),
    (366,[3,4,8,9,16,27,32,64,81,128,243,256]), (793,[61]), (611,[13,169]), (376,[47]), (368,[4,8,16,32,64,128,256]), (621,[23,529]),
    (549,[3,9,27,81,243]), (488,[61]), (364,[4,8,16,32,64,128,256]), (585,[7,13,49,169,343]), (555,[3,5,9,25,27,81,125,243]), (518,[37]),
    (374,[4,7,8,16,32,49,64,128,256,343]), (561,[11,17,121,289]), (573,[3,9,27,81,243]), (382,[191]), (386,[4,8,16,32,64,128,256]), (579,[193]),
    (591,[3,9,27,81,243]), (394,[197]), (392,[4,8,16,32,64,128,256]), (609,[7,49,343]), (597,[3,9,27,29,81,243]), (398,[199]),
    (400,[4,8,16,32,64,128,256]), (565,[5,25,125]), (791,[113]), (378,[7,49,343]), (372,[3,4,8,9,16,27,32,64,81,128,243,256]), (713,[31]),
    (667,[23,529]), (406,[29]), (384,[4,7,8,16,32,49,64,128,256,343]), (627,[3,9,27,81,243]), (605,[11,19,121,361]), (410,[5,25,125]),
    (402,[4,8,16,32,41,64,128,256]), (633,[3,9,27,67,81,243]), (1055,[211]), (430,[5,25,125]), (396,[4,8,16,32,43,64,128,256]), (639,[3,9,11,27,81,121,243]),
    (923,[71]), (416,[13,169]), (404,[4,8,16,32,64,128,256]), (909,[101]), (651,[3,9,27,81,243]), (448,[7,31,49,343]),
    (412,[4,8,16,32,64,128,256]), (927,[103]), (657,[3,9,27,81,243]), (584,[73]), (418,[4,8,16,32,64,128,256]), (665,[11,19,121,361]),
    (623,[5,7,25,49,125,343]), (534,[89]), (390,[3,4,8,9,16,27,32,64,81,128,243,256]), (635,[5,13,25,125,169,625]), (889,[127]), (462,[7,49,343]),
    (408,[3,4,8,9,11,16,27,32,64,81,121,128,243,256]), (629,[17,289]), (703,[37]), (456,[19,361]), (414,[3,4,8,9,16,27,32,64,81,128,243,256]), (805,[23,529]),
    (637,[5,7,25,49,125,343,625]), (442,[13,169]), (422,[4,8,16,17,32,64,128,256,289]), (1477,[211]), (679,[7,49,343]), (582,[97]),
    (428,[3,4,8,9,16,27,32,64,81,128,243,256]), (1177,[107]), (693,[11,121]), (420,[3,7,9,27,49,81,243,343]), (446,[4,5,8,16,25,32,64,125,128,256]), (2453,[223]),
    (715,[11,121]), (450,[5,13,25,125,169]), (444,[3,4,8,9,16,27,32,64,81,128,243,256,432]), (851,[37]), (943,[23,529]), (492,[41]),
    (440,[3,4,8,9,16,27,32,64,81,128,243,256,432]), (655,[5,11,25,121,125,625]), (917,[131]), (476,[7,49,343]), (432,[4,8,16,17,32,64,128,256,289]), (669,[3,9,27,81,243]),
    (1115,[223]), (460,[5,25,125]), (452,[4,8,16,23,32,64,128,256]), (1017,[113]), (663,[3,9,27,81,243]), (494,[13,17,169,289]),
    (454,[4,8,16,19,32,64,128,256,361]), (681,[227]), (675,[3,9,27,81,243]), (470,[5,25,125]), (458,[4,8,16,32,47,64,128,256]), (687,[229]),
    (699,[3,9,27,81,243]), (466,[233]), (464,[4,8,16,32,64,128,256]), (725,[29]), (685,[5,25,125,625]), (548,[137]),
    (468,[4,8,16,32,64,128,256]), (689,[3,9,13,27,81,169,243]), (901,[53]), (510,[17,289]), (472,[3,4,5,8,9,16,25,27,32,64,81,125,128,243,256]), (767,[59]),
    (741,[13,169]), (480,[3,9,19,27,81,243,361]), (478,[4,5,8,16,25,32,64,125,128,256]), (1673,[239]), (735,[7,49,343]), (486,[3,5,9,25,27,81,125,243]),
    (482,[4,8,16,32,64,128,256]), (1205,[241]), (695,[5,25,125,625]), (556,[139]), (484,[4,8,16,32,64,128,256]), (737,[11,121]),
    (871,[67]), (520,[13,169]), (490,[4,5,8,16,25,32,64,125,128,256]), (763,[7,49,343]), (981,[109]), (516,[3,9,27,81,243]),
    (500,[4,8,16,32,43,64,128,256]), (745,[5,25,125,625]), (1341,[149]), (504,[3,9,27,81,243]), (502,[4,7,8,16,32,49,64,128,256,343]), (1255,[251]),
    (705,[5,25,125,625]), (522,[3,9,27,47,81,243]), (506,[4,8,16,29,32,64,128,256]), (781,[11,23,121,529]), (1065,[71]), (530,[3,5,9,25,27,81,125,243]),
    (508,[4,8,16,32,53,64,128,256]), (1143,[127]), (711,[3,9,27,81,243]), (632,[79]), (514,[4,8,16,32,64,128,256,512]), (771,[257]),
    (717,[3,9,27,81,243]), (956,[239]), (524,[4,8,16,32,64,128,256,512]), (1179,[131]), (723,[3,9,27,81,243]), (964,[241]),
    (526,[4,8,16,32,64,128,256,512]), (789,[263]), (747,[3,9,27,81,243,729]), (664,[83]), (532,[4,8,16,32,64,128,256,512]), (777,[7,19,49,343,361]),
    (753,[3,9,27,37,81,243,729]), (1004,[251]), (536,[4,8,16,32,64,128,256,512]), (1005,[67]), (759,[3,5,9,25,27,81,125,243,625,729]), (572,[11,23,121,529]),
    (538,[4,8,13,16,32,64,128,169,256,512]), (807,[269]), (765,[3,9,27,81,243,729]), (544,[5,17,25,125,289]), (542,[4,8,16,32,64,128,256,512]), (813,[271]),
    (783,[3,9,27,81,243,729]), (580,[29]), (550,[4,5,8,16,25,32,64,125,128,256,512]), (803,[11,121]), (949,[73]), (546,[13,169]),
    (528,[3,4,7,8,9,16,27,32,49,64,81,128,243,256,343,512]), (869,[11,121]), (1027,[79]), (598,[13,169]), (540,[4,8,16,23,32,64,128,256,512,529]), (775,[3,5,9,25,27,81,125,243,625,729]),
    (899,[31]), (638,[29]), (552,[4,8,11,16,32,64,121,128,256,512]), (795,[3,9,23,27,81,243,529,729]), (785,[5,25,53,125,625]), (628,[157]),
    (554,[4,8,16,32,64,128,256,512]), (831,[277]), (801,[3,9,27,81,243,729]), (712,[89]), (560,[4,8,16,32,64,128,256,512]), (815,[5,7,25,49,125,343,625]),
    (1467,[163]), (558,[3,9,27,81,243]), (562,[4,8,16,31,32,64,128,256,512]), (1405,[281]), (825,[5,25,125,625]), (564,[3,9,11,27,81,121,243]),
    (566,[4,8,16,32,47,64,128,256,512]), (1415,[283]), (835,[5,25,125,625]), (668,[167]), (568,[4,8,16,32,64,128,256,512]), (1207,[71]),
    (697,[17,289]), (574,[41]), (570,[4,7,8,16,32,49,64,128,256,343,512]), (817,[3,5,9,19,25,27,81,125,243,361,625,729]), (989,[43]), (644,[23,529]),
    (576,[4,7,8,16,32,49,64,128,256,343,512]), (837,[3,9,27,81,243,729]), (1085,[31,961]), (590,[5,7,25,49,125,343]), (578,[4,8,16,32,59,64,128,256,512]), (799,[17,289]),
    (893,[47]), (608,[19,361]), (586,[4,8,16,32,64,128,256,512])]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem replay_ok : replay certificate 1 2 7 2 = true := by
  decide +kernel

private lemma replay_sound {p i : ℕ} (hp : p.Prime) (lim : p ≤ 300) (hne : p ≠ 7)
    (div : p ∣ A336957 i) (first : ∀ j, 1 ≤ j → j < i → ¬ p ∣ A336957 j)
    (xs : List (ℕ × List ℕ)) {k u v s P : ℕ}
    (hk : 2 ≤ k) (hi : k < i) (hu : A336957 (k-1) = u) (hv : A336957 k = v)
    (seen : Seen s k) (absent : ¬ p ∣ P) (ok : replay xs u v s P = true) :
    ∃ r : ℕ, r.Prime ∧ r ≤ 3 ∧ r ∣ A336957 (i - 1) ∧ ¬ r ∣ A336957 (i - 2) := by
  induction xs generalizing k u v s P with
  | nil =>
    rw [replay, beq_iff_eq] at ok
    exact (absent ((Nat.dvd_factorial hp.pos lim).trans (Nat.dvd_of_mod_eq_zero ok))).elim
  | cons z xs ih =>
    obtain ⟨x,ys⟩ := z
    rw [replay, Bool.and_eq_true] at ok
    have hx := greedy hk hu hv seen ok.1
    by_cases eq : i = k+1
    · subst i
      rw [show k+1-1 = k by omega, show k+1-2 = k-1 by omega, hv, hu]
      have h := ok.1
      simp only [stepOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
      rcases h.2 with (⟨h₂,h₂'⟩ | ⟨h₃,h₃'⟩) | hlast
      · exact ⟨2,Nat.prime_two,by decide,Nat.dvd_of_mod_eq_zero h₂, fun d => h₂' (Nat.mod_eq_zero_of_dvd d)⟩
      · exact ⟨3,Nat.prime_three,le_rfl,Nat.dvd_of_mod_eq_zero h₃, fun d => h₃' (Nat.mod_eq_zero_of_dvd d)⟩
      · rw [hx] at div
        have hdiv := div.trans (Nat.dvd_of_mod_eq_zero hlast)
        exact ((hp.dvd_mul.mp hdiv).elim (fun d => hne ((Nat.prime_dvd_prime_iff_eq hp
          (show Nat.Prime 7 by decide)).mp d)) absent).elim
    · have hx' : ¬ p ∣ x := hx ▸ first (k+1) (by omega) (by omega)
      exact ih (k := k+1) (by omega) (by omega) (by simpa only [Nat.add_sub_cancel] using hv)
        hx (seen_add seen hx) (fun d => (hp.dvd_mul.mp d).elim absent hx') ok.2

theorem OMA.solution : OMA.R_oeis_a337648_R1_H2_R1_H3_R1.H1 := by
  intro p i lim hp hne hi div first
  have h₂ := first 2 (by decide) hi
  rw [A336957_two] at h₂
  exact replay_sound hp lim hne div first certificate (k := 2) le_rfl hi A336957_one
    A336957_two initial_seen h₂ replay_ok
