import OMAReductions.R_oeis_a337648_R1_H2_R1_H3_R1_H2_R1

-- Step oeis-a337648.R1.H2.R1.H3.R1.H2.R1.H1
-- Credit: @Cube-Oakley
-- Source: https://oeis.org/A337648 and https://oeis.org/A336957
-- Statement by Sudharsan Rajendiran. The cutoff reductions are by @walterreade.

/-!
# First multiples of odd primes in the Enots Wolley sequence

The earlier interval through 300 is treated separately by @Tina-Sprant in
https://github.com/lefttosolve2/open-math-agents/pull/374202. That approach
checks each smaller choice. Here a geometric series produces the bitmap of
multiples of a divisor, so one containment test covers all smaller values.

A candidate must share a prime with its predecessor, avoid every prime of
the term two steps back, and have a prime absent from the predecessor.
The last condition is needed for the next step. Conversely the infinite
extension lemma below makes every unused positive candidate satisfying
those conditions attainable.

The kernel verifies an entire prefix from just its proposed factorizations.
It checks both the exact first multiple and its cofactor. Above 367 the
cofactor is always 2 in this prefix. The input was produced independently
by a greedy search and compared with the OEIS table, which is not assumed.
-/

namespace EnotsSieve
open OMA.S_oeis_a337648

/-! Greedy lower and upper bounds from the merged first-occurrence proof by @king-p3nguin. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56f84112f30cb9be497710435129bb34aff1005c/proofs/oeis-a337648.R1.H2.R1.H1.lean#L7-L492 (via LTS Wiki)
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

/-! Bits numbered 0, p, 2p, ..., below c, using one geometric quotient. -/

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 2^p * geom p k + 1

private lemma geom_eq (p k : ℕ) : (2^p - 1) * geom p k + 1 = 2^(p*k) := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    rw [geom, Nat.mul_succ p k, pow_add, ← ih]
    have h : 2^p - 1 + 1 = (2:ℕ)^p := Nat.sub_add_cancel (Nat.succ_le_of_lt (pow_pos (by decide : (0 : ℕ) < 2) p))
    calc
      _ = ((2^p - 1) * geom p k) * 2^p + (2^p - 1 + 1) := by ring
      _ = _ := by rw [h]; ring

private lemma geom_bit {p : ℕ} (hp : 0 < p) (k j : ℕ) :
    (geom p k).testBit j = true ↔ ∃ t < k, j = p * t := by
  induction k generalizing j with
  | zero => simp [geom]
  | succ k ih =>
    have h : 1 < (2:ℕ)^p := one_lt_pow₀ (by decide) hp.ne'
    rw [geom, Nat.testBit_two_pow_mul_add _ h]
    split
    next hj =>
      rw [show (1:ℕ) = 2^0 by decide, Nat.testBit_two_pow, decide_eq_true_eq]
      constructor
      · rintro rfl
        exact ⟨0, by omega, by simp⟩
      · rintro ⟨_|t, _, ht⟩
        · simpa using ht.symm
        · rw [Nat.mul_succ] at ht
          omega
    next hj =>
      rw [ih]
      constructor
      · rintro ⟨t, ht, e⟩
        exact ⟨t+1, by omega, by rw [Nat.mul_succ]; omega⟩
      · rintro ⟨_|t, ht, e⟩
        · simp at e
          omega
        · exact ⟨t, by omega, by rw [Nat.mul_succ] at e; omega⟩

private def multiples (p c : ℕ) : ℕ :=
  (2^(p*((c-1)/p+1))-1)/(2^p-1)

private lemma multiples_bit {p c j : ℕ} (hp : 0 < p) (hj : j < c) :
    (multiples p c).testBit j = true ↔ p ∣ j := by
  have h : 0 < (2:ℕ)^p-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hp.ne')
  unfold multiples
  rw [← geom_eq, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ h, geom_bit hp]
  constructor
  · rintro ⟨t, _, ht⟩
    exact ⟨t, ht⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm]; omega)), rfl⟩

private def crosses (c : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: l => multiples p c ||| crosses c l

private lemma crosses_bit {l : List ℕ} {j c : ℕ}
    (hl : ∀ p ∈ l, p.Prime) (hj : j < c) :
    (crosses c l).testBit j = true ↔ ¬ Nat.Coprime j l.prod := by
  induction l with
  | nil => simp [crosses]
  | cons p l ih =>
    have hp := hl p (by simp)
    rw [crosses, Nat.testBit_or, Bool.or_eq_true, multiples_bit hp.pos hj,
      ih (fun q hq => hl q (by simp [hq])), List.prod_cons,
      Nat.coprime_mul_iff_right, Nat.coprime_comm (m := p) (n := j), hp.coprime_iff_not_dvd]
    tauto

private def pack : List ℕ → ℕ
  | [] => 0
  | m :: ms => 2^m ||| pack ms

private lemma pack_bit (j : ℕ) (l : List ℕ) :
    (pack l).testBit j = true ↔ j ∈ l := by
  induction l with
  | nil => simp [pack]
  | cons m l ih => rw [pack, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih, List.mem_cons, eq_comm (a := m)]

/-! Each 72-bit record lists prime factors in decreasing order. Field j starts at j = 1
and has ⌈18/j⌉ bits. Sixty-four records fit in one table entry. A zero record
has empty product 1. The data are only proposals, verified by the kernel below. -/

private def lookup (t : ℕ) : ℕ :=
  if t < 16 then
    if t < 8 then
      if t < 4 then
        if t < 2 then
          if t < 1 then
            0x4100C00050000000004100C00070000000000001C00170000000000001400170000000084100800050000000000000800290000000000000C00290000000000180C00110000000000100800110000000000000800250000000000000C00250000000000180C001D00000000000008001D0000000000101400070000000000181400070000000000180C000D00000000001008000D00000000000008001F0000000000000C001F0000000000180C000B00000000001008000B00000000001014000500000000000014001D0000000000000C001D0000000004100C00030000000000100800130000000000001400130000000000181400050000000004100800030000000004100800070000000000001C00110000000000001400110000000000100C00050000000000100C00070000000000001C000D00000000000014000D0000000004100800050000000000000800170000000000000C00170000000000000C00130000000000000800130000000000000800110000000000000C00110000000000180C000700000000001008000700000000000008000D0000000000000C000D0000000000180C000500000000001008000500000000000008000B0000000000001C000B0000000000000C00070000000000100C000300000000000008000500000000000014000B0000000000000C000B0000000000100800030000000000000800070000000000001400070000000000000C0005000000000000080003000000000000000002000000000000000000000000000000000000
          else
            0x4100C000B0000000000101C000B0000000000001C00290000000000001400290000000084100C00050000000004100800110000000000003400110000000000003400130000000000100C00130000000004180C00070000000000001C002500000000000014002500000000001014000D0000000000000800430000000000000C00430000000000180C001F00000000001008001F00000000000008003D0000000000000C003D0000000000000C003B00000000000008003B0000000000000800350000000000000C003500000000001814000D00000000041008000D00000000001008001D0000000000001C001D0000000000001C002F00000000000008002F0000000084180C000300000000001814000B0000000000002C00170000000000100800170000000884100800030000000000180C00130000000000002C001300000000041008000B0000000004180C00050000000006180C00070000000000001C002B00000000000008002B0000000000100C00110000000000002C00110000000000002C000D0000000000100C000D0000000084100800070000000000281400070000000006180C00050000000084100C00030000000004100800130000000000001C00130000000000181C00070000000000100C000B00000000001014000B00000000000014002F0000000000000C002F0000000004180C000300000000041014000500000000000014002B0000000000000C002B0000000084100800030000000000101C00070000000000001C001F00000000000014001F
        else
          if t < 3 then
            0x4884100800030000000084101400050000000000001400650000000000000C00650000000000100C001F00000000001008003B00000000000014003B0000000006181400070000000004101C00070000000000000800610000000000000C00610000000000180C002F00000000001008002F0000000000101C00130000000000181400130000000000181400170000000004100800170000000000100800530000000000000C00530000000000000C005900000000000008005900000000001014001300000000000044001300000000000044001D0000000000100C001D0000000084100C00070000000000001C00350000000000001400350000000000101400110000000086180C00030000000006180C000B0000000000002C002B00000000001008002B0000000884100C00030000000000181400110000000000001400530000000000000800530000000004180C000B0000000000002C001D00000000000034001D0000000004100C000D00000000041814000500000000002814000B0000000000002C00290000000000100800290000000000100C00170000000000181C000D0000000000281C000700000008841008000500000000000008004F0000000000000C004F0000000000180C002500000000001008002500000000841008000B0000000000181C000B0000000000000C00490000000000000800490000000000000800470000000000000C00470000000006181400050000000004101400070000000000101C000D0000000000003400170000000000180C0017
          else
            0x8007F00000000001014001D0000000000001400430000000000001C00430000000084180C00070000000086180C000500000000002814001100000000000044001F00000000041008001F0000000000100C00290000000006181C00070000000000001C003D00000000001008003D0000000084100C000B0000000000002C001F00000000000034001F0000000004180C000D0000000884100C00050000000000281400170000000000004400170000000000101C00110000000004100C00130000000000180C003B0000000000001C003B00000008841008000700000000041014000D0000000000003400290000000000180C00290000000000100C00250000000000102C000B0000000000002C003D00000000000014003D0000000004181400070000000004100C00170000000000004C00170000000000004C001D00000000041008001D0000000884180C00030000000000181C00130000000000001C006B00000000000008006B0000000000000800710000000000000C00710000000000180C003500000000001008003500000000000008006D0000000000000C006D0000000006180C000D00000000841008000D00000000042814000500000000000014006B0000000000000C006B0000000004100C00110000000000101400170000000000281C000B0000000000001C00670000000000000800670000000084180C00050000000000181C00110000000000001C006500000000000008006500000000041014000B0000000000001400670000000000000C0067
      else
        if t < 6 then
          if t < 5 then
            0x101C00170000000000100800970000000000000C00970000000000000C009D00000000000008009D0000000000100800950000000000000C009500000000061814000B0000000004101C000B00000000001008005900000000000014005900000000001814001D0000000004180C001100000000001008004F00000000000014004F0000000000281400130000000084100800130000000000100C00490000000000001400490000000000001400970000000000000800970000000000100C00470000000000001C00470000000000001C00950000000000000800950000000084181400050000000000181C00170000000000001C00490000000000100800490000004884100800050000000000281C000D0000000000182C000D0000004884100C00030000000004100800250000000000002C00250000000000002C002F0000000000100C002F0000000004181C00070000000000281C001100000000000044002B0000000000100C002B0000000084100C000D00000000002814000D00000000000014004700000000001008004700000000000008008B0000000000000C008B0000000000000C008900000000000008008900000000001014001F00000000C6180C00050000000006180C001100000000841008001100000000041008002B0000000000180C002B0000000000180C00430000000000100800430000000084101400070000000006281400050000000000000C00830000000000000800830000000000102C000D0000000000182C000B0000000000000C007F
          else
            0x4101C000D00000000041008003D0000000000180C003D0000000006180C001700000000841008001700000000041008002F00000000000034002F00000000000034003D0000000000100C003D0000000000100C00530000000000001C00530000000000001C00B50000000000000800B50000000884180C000500000000C6180C00070000000000001C00B30000000000000800B30000000004100800350000000000002C00350000000000002C003B0000000000100C003B0000000000100C004F0000000000001C004F0000000000381C000B00000008841008000B0000000004101400130000000000001400B50000000000000C00B50000000004100C001D0000000004101400110000000000001400B30000000000000C00B30000000004180C001300000000001008006D00000000000014006D0000000000001400AD0000000000000800AD0000000884100C000700000000001814002B00000000000034002B00000000001034000D0000000004281400070000000000001C00AD0000000000000C00AD00000000041814000B0000000000101C001F0000000000004C001F0000000006180C00130000000886180C000300000000001014002500000000000034002500000000001834000D0000000000100C00350000000000100800610000000000001400610000000000181400290000000004100800290000000000000800A70000000000000C00A70000000000000C00A30000000000000800A300000000841008001F00000000001814001F000000000628140007
        else
          if t < 7 then
            0x1008006B0000000000100C00610000000000001C00610000000000001C00D30000000000000800D30000000000103400110000000000381C000D0000000000281C00170000000004180C00170000000084100C00130000000000004C00250000000000004400250000000084100C00110000000004181C000B0000000000001C007F00000000000014007F00000000041814000D0000000000100C00590000000000001C00590000000000281C00130000000000102C00130000000004100800490000000000180C00490000000000180C00670000000000100800670000004884100800070000000000181C001F0000000000180C006500000000001008006500000008841008000D0000000000003400470000000000180C00470000000084180C000B00000000001014002B0000000000001400D30000000000000C00D30000000000100C00430000000000101400290000000000282C000B0000000000182C00130000024884100800030000000000101C001D0000000000005C001D0000000000005C001F0000000004100C001F0000000086180C00070000000000001C00710000000000001400710000000884101400050000000000000800C70000000000000C00C70000000000181C001D0000000084101C00070000000000000800C50000000000000C00C50000000000000C00C10000000000000800C10000000000000800BF0000000000000C00BF0000000000182C00110000000000102C00110000000000101C002500000000001814002500000000061814000D
          else
            0x800FB0000000884180C00070000000000180C00950000000000001400950000000084281400050000000004100C002B0000000000180C006D0000000000001C006D0000000004281C000700000000841014000D0000000000003400430000000000002C00430000000004102C000B00000000001008008B00000000000014008B0000000000001400F10000000000000800F100000008C6180C00030000000006281C00070000000000001C00EF0000000000000800EF0000004884100C000500000000001834001300000000000034003B00000000041008003B0000000004181400110000000000004400350000000000003400350000000084180C000D00000000001008008900000000000014008900000000002814001D00000000841008001D0000000000000800E90000000000000C00E90000000000000C00E50000000000000800E500000000001014002F00000000C6181400050000000000000C00E30000000000000800E30000000000103400130000000000183400110000000000180C00710000000000100800710000000004101400170000000000001400DF0000000000000C00DF0000004884180C00030000000004101C00110000000000001C008300000000000014008300000000841014000B0000000004100C00290000000000005C00290000000000005C00250000000004100C00250000000086181400050000000000282C000D0000000000002C00DF0000000000000800DF0000000084181400070000000006181C000B0000000000002C006B
    else
      if t < 12 then
        if t < 10 then
          if t < 9 then
            0x801190000000004180C001F0000000000180C00A30000000000001400A30000000884101400070000000004100800590000000000180C00590000000000000C011500000000000008011500000000001008009D00000000000014009D0000000000181400350000000084100C00170000000000102C001D00000000000074001F00000000002814001F0000000886180C000500000000001034001700000000000034004F0000000000002C004F0000000884100C000B0000000004181C000D0000000000003400490000000000002C004900000000042814000B00000000041014001D0000000006180C001D0000000000000C010F00000000000008010F0000000884100800110000000006181400110000000000000C010D00000000000008010D0000000004102C000D0000000000182C00170000000000181400430000000004100800430000000000100800FB0000000000000C00FB0000000000181C00250000000004101C00130000000004100800530000000000180C00530000000000000C01070000000000000801070000000000100800F10000000000000C00F10000000000180C00830000000000100800830000000000100800EF0000000000000C00EF0000000000000C010100000000000008010100000000041008004F0000000000180C004F0000000000180C007F00000000001008007F0000000000101400350000000000181400470000000000002C00470000000000102C00170000000004180C001D00000000001814002F0000000000001400FB
          else
            0x801370000000000101C003B00000000000044003B0000000000184400110000000000100C00670000000084101C000D0000000000382C000B0000000000182C001F00000000041014001F0000000084281400070000000000181C00290000000000000C01330000000000000801330000000004381C00070000000000001C011B0000000000000C011B0000000084180C00110000000084100800290000000000004C002900000000061814001300000000001014003D0000000000101C002F0000000000001C01190000000000000C01190000000884181400050000000084101C000B0000000000382C000D0000000000003400650000000000100C00650000000086180C000B0000000000282C00110000000000381C00110000000084181C00070000000884100C000D00000000002834000D0000000000281400250000000084100800250000000000101C002B0000000006181C000D0000000000000C01250000000000000801250000000884100800130000000000004C002F00000000000044002F00000000001044001100000000001014003B0000000000281C001F0000000006180C001F0000024884100C00030000000004101C00170000000000005C002B0000000000004C002B0000000004181400130000000000101C00290000000000004400290000000000004400470000000004100800470000000000100800A70000000000001400A700000000000014011B00000000000008011B0000000004100C002F00000000062814000B000000000000140119
        else
          if t < 11 then
            0x84180C00130000000000101400590000000000002C00590000000000002C00710000000000100C00710000004884100C00070000000000001C00C50000000000001400C500000000841014001100000000001008014B0000000000000C014B0000000000000C015100000000000008015100000000841008002F0000000000181C002F00000000062814000D0000000000101400430000000000101C00350000000000004C003500000000001844001300000000841814000B00000000041034000D00000000000034006B0000000000180C006B0000000004180C00250000000000100800C10000000000001400C100000000000014014B00000000000008014B0000000000100C006D00000000C6181400070000000000001C00A30000000000100800A30000000000100800BF0000000000001400BF00000000001814003D0000004886180C00030000000000101C00530000000000002C00530000000000182C001D0000000086181400070000000000101400530000000000003400530000000000183400170000000000100C006B0000000004100800890000000000001C00890000000000181C002B0000000004100C003500000000042814000D000000000A281400070000000000381C00130000000000104400130000000000102C001F00000000C6180C000B0000000000000C013D00000000000008013D00000248841008000500000000001814003B0000000000000C01390000000000000801390000000004100800610000000000180C00610000000000000C0137
          else
            0x4100C003D0000000004182C000B0000000000002C008B0000000000001C008B0000000004181C00110000004884180C000500000000002814002F0000000000005C002F0000000884100800170000000000102C00290000000006180C002900000000C62814000500000000001014004900000000000008016F0000000000000C016F0000000000180C00B50000000000100800B50000000000102C00250000000006182C000B0000000000184C00130000000000104C00130000000004102C00110000000006181C00110000000000000C01670000000000000801670000000884101C00070000000000001C01610000000000000C01610000000004181400170000000000101400610000000000002C00610000000000002C00B30000000000100800B30000000004100C003B0000000000181400490000000000001401610000000000000801610000000004180C00290000000000281400290000000000283400110000000086180C000D0000000084100C001D0000000000281C001D0000000000282C001300000048841008000B00000000001034001F00000000C6180C000D0000000000000C015D00000000000008015D0000000000101400470000000006181400170000000000000C015B00000000000008015B0000000004281C000B0000000006381C00070000000000180C00AD0000000000100800AD0000000000100800C70000000000001400C700000000002814002B00000000841008002B00000000001034001D0000000000007400250000000006180C0025
      else
        if t < 14 then
          if t < 13 then
            0x801910000000884180C000B0000000000180C00EF0000000000001400EF00000048841014000500000000001008017B0000000000000C017B0000000000000C018D00000000000008018D0000000004101C001D00000000001834001D00000000001814004F00000000001014004F0000000000100801750000000000000C01750000000000180C00C50000000000100800C50000000004100800650000000000002C00650000000000002C00830000000000100C00830000000884100C001100000000000044005900000000000034005900000000841814000D0000000000100C00A70000000000001C00A70000000000381C00170000000000104400170000000000100800E90000000000001400E90000000000001401850000000000000801850000000004180C002B0000000006281C000B00000000000014017F00000000000008017F0000124884100800030000000000181C003B0000000000004C003B00000000841014001300000000041008009D0000000000001C009D0000000000181C00350000000000100C007F0000000000100800E50000000000001400E500000000000014017B00000000000008017B0000000000100C00970000000000001C00970000000000001C01750000000000000801750000000086281400050000000000281C00250000000000007C00250000000084100C001F0000000886180C00070000000000001C00E30000000000001400E30000000004101400250000000004100C004300000000000044004300000000000044003D
          else
            0x41008006B0000000000101C00430000000000004C00430000000000004C00470000000004100C00470000000084100C002900000000000074002900000000000074002F0000000004180C002F0000000884181400070000000000282C00170000000000005C00350000000084100800350000000000101400890000000000180C00890000000000180C00D30000000000100800D30000000000100801990000000000000C01990000000000000C01A50000000000000801A500000008841014000B0000000000182C00250000000000000C01A30000000000000801A30000000004281C000D0000000000001C01910000000000000C01910000000000100C008B00000000041034001100000000003834000D0000000006181C00130000000004102C001300000000042814001100000000001844001700000000001834001F00000048841008000D0000024884100800070000000000001C01850000000000000C01850000000084180C001700000000041008006D0000000000002C006D0000000000002C006700000000041008006700000000841008003D0000000000004C003D00000000002834001300000000041014002900000008841008001D00000000000074002B0000000006180C002B00000008C6180C00050000000004101C001F0000000000001C017F0000000000000C017F0000000000100C00890000000000101C003D000000000A281C00070000000000001401990000000000000801990000000004181C00130000000CC6180C0005000000000000140191
        else
          if t < 15 then
            0x4100800710000000084181C000B0000000000001C010D00000000000014010D00000008861814000500000000001044001F0000000000007C00290000000000182C00290000000000100C00950000000084101C00110000000000001C01C10000000000000C01C10000000084100C00250000000000102C00350000000000281400350000000000181400590000000086181C00070000000000100801070000000000001401070000000000001401C10000000000000801C10000000004100C004900000000C6181C00070000000000001C00DF0000000000100800DF00000000841014001700000000061814001D0000000000000C01BB0000000000000801BB0000000000100801B10000000000000C01B10000000000000C01B70000000000000801B70000000000103400250000000006182C000D0000000000184C00170000000000104C00170000000000102C002B0000000000382C00110000000000181C003D00000000041814001D00000008841008001F0000000000007C002F0000000006180C002F0000024884180C00030000000000100801010000000000001401010000000000001401B10000000000000801B10000000086180C00110000000000004400610000000000003400610000000004182C000D0000000000101C004900000000000044004900000000062814001100000000041014002B00000000041008008B0000000000180C008B0000000000000C01AF0000000000000801AF00000000841008005300000000001814005300000000001814006B
          else
            0x101C004700000008841014000D0000000000183400250000000000000C01EB0000000000000801EB0000000004101400350000000006180C00350000000000000C01E70000000000000801E70000000004103400130000000006281400130000000000000C01DF0000000000000801DF000000088428140005000000000A2814000B0000000000182C002B0000000004180C003500000000001014006D00000000000034006D00000000000034009D0000000000100C009D0000000004100C005300000000000044005300000000000044004F0000000004100C004F0000000084102C000B0000000000002C009D0000000000180C009D0000000884180C000D0000000004101C002500000000000094002B0000000000007C002B00000000041814001F0000000004181C00170000000000005C00490000000000004C00490000000884100C00130000000004180C003D0000000000005C003D0000000000005C003B00000000841008003B0000000084281C00070000000000181C00430000000000000C01D30000000000000801D300000000042814001300000000061814001F0000000000000C01CF0000000000000801CF00000000001044001D00000000C6180C00110000000000000C01CD0000000000000801CD00000000041014002F0000000006281C000D0000000000000C01C90000000000000801C90000000004100800970000000000180C00970000000000180C00E30000000000100800E3000000000010140067000000000000340067000000000000340071
  else
    if t < 24 then
      if t < 20 then
        if t < 18 then
          if t < 17 then
            0x4100800830000000000100801F70000000000000C01F70000000000000C020B00000000000008020B0000000004100800A70000000000180C00A70000000000000C020900000000000008020900000000001014006B0000000000001401F30000000000000C01F30000000000100C00AD0000000000105C001700000000002834001700000000C61814000B0000000000102C002F0000000000104C001D00000000000074003B00000000002814003B00000000841814001100000000001034003500000000000074003500000000001844001D0000000084100C002B0000000000100801250000000000001401250000000000181400610000000086180C00130000004884100800110000000000284400110000000000001401FD0000000000000801FD00000000041834000D0000000000181C00470000000000281C00290000000000101400650000000084180C001D0000000000381C001D0000000000382C00130000000004102C00170000000000100801150000000000001401150000000000001401F70000000000000801F70000004884180C00070000000000001C010F00000000000014010F00000000861814000B0000000004100800C70000000000001C00C70000000006181C001700000048C6180C000300000000041008007F0000000000002C007F0000000000002C00A30000000000100C00A30000000000100C00C10000000000001C00C10000000000001C01F30000000000000801F30000024884100C00050000000000180C00BF0000000000001C00BF
          else
            0x8023300000000041044001100000000001844001F0000000000181400670000004884101400070000000000104C001F00000000C6180C00130000000000180C011900000000001008011900000000001014007100000000C62814000700000000003834001100000000001034002B00000000001008013300000000000014013300000000000014022D00000000000008022D0000000084100C002F0000000006180C003D00000000002814003D00000000842814000B0000000004182C00110000000000181C00490000000000001C02230000000000000802230000000004181400250000000000282C001D0000000000002C00B50000000000100C00B50000000084181C000D0000000000582C000D0000000000002C010F00000000001008010F0000000084180C001F0000000000381C001F0000000000001C021D00000000000008021D0000004886180C00050000000000182C002F0000000000002C010D00000000001008010D0000000000100C00B30000000000185C00170000000000005C00430000000084100800430000000000101C004F0000000000001C01FD0000000000000C01FD0000000004100C00590000000004381C000B0000000000281C002B0000000000181400650000000004180C003B0000000000103400290000000000003400890000000000002C00890000004884100C000B0000000884100C00170000000000005C004F0000000000004C004F0000000084101C001300000000862814000700000000061834000D000000000000340083
        else
          if t < 19 then
            0x802510000000000101400970000000000002C00970000000000002C00C50000000000100C00C500000000861814000D0000000000281C002F00000000000094002F00000008841008002500000000041014003D00000000001814006D0000000000000C024B00000000000008024B0000000884101C000B0000000006381C000B0000000006180C00490000000084100800490000000004282C000B0000000000001402230000000000000C02230000000004100C00610000000004281C001100000000000014021D0000000000000C021D0000124884100C00030000000004101C002B0000000000001C013D00000000000014013D00000000841014001D0000000884181C00070000000000001C01390000000000001401390000000004281400170000000004100800950000000000002C00950000000000002C00BF0000000000100C00BF0000000000100C00E50000000000001C00E50000000000001C02410000000000000802410000000084181400130000000006181400250000000000009400290000000004101C00290000000004100800B30000000000180C00B30000000000000C023B00000000000008023B00000000001008013700000000000014013700000000000014023900000000000008023900000008C6180C00070000000006281400170000000000005C00470000000084100800470000000084102C000D0000000000183400290000000000180C011B00000000001008011B00000000041014003B0000000006180C003B0000000000000C0233
          else
            0x4884100C000D0000000004102C001D0000000000002C00C10000000000180C00C10000000086180C001700000000001014007F0000000000001402410000000000000C02410000000004100C00670000000004101C002F0000000000001C02390000000000000C02390000000004181400290000000084101C00170000000000001C015B00000000000014015B000000008A281400050000000004381C000D0000000CC6180C00070000000000000C026B00000000000008026B00000000841014001F0000000000181400710000000000000C02690000000000000802690000000000104400250000000006182C00110000000000000C026500000000000008026500000000001034002F00000000001834002B0000000000000C025F00000000000008025F0000000000101C00590000000000001C022D0000000000000C022D0000004884181400050000000004100800E90000000000001C00E90000000000181C004F0000000004100C00650000000000100801510000000000001401510000000000001402590000000000000802590000000004180C00430000000000281400430000000000001402570000000000000802570000000004181C001D0000000000382C00170000000000002C00C70000000000100C00C70000000084100C00350000000000007C00350000000000282C001F0000000886180C000B0000000884180C0011000000000028440013000000000A2814000D0000000004103400170000004884100800130000000000184C001D0000000000000C0251
      else
        if t < 22 then
          if t < 21 then
            0x4100800A300000000841034000D0000000000003400C70000000000180C00C70000024886180C00030000000000101C00610000000000001C016700000000000014016700000000842814000D0000000000100C00FB0000000000001C00FB0000000000001C028700000000000008028700000000041814002F000000000000A4002F000000000000A4002B00000000041814002B0000000084100800650000000000004400650000000006281C00110000124884100800050000000004102C001F0000000000184C001F0000000000000C02830000000000000802830000000000102C004700000000002814004700000000C61814000D0000000004100C006B00000000001008015D00000000000014015D0000000000001402810000000000000802810000000004180C00470000000006282C000B0000000000002C013D00000000001008013D0000024884100C00070000000000383400130000000000003400D30000000000100C00D300000008841814000B0000000000002C00F10000000000001C00F10000000886181400070000000000105C001D0000000000005C00530000000000004C00530000000004182C00130000000004181C001F000000000A381C000700000000002814004F00000000841008004F0000000000102C003B0000000000182C00350000000000000C02770000000000000802770000000004281C00130000000000181C00530000000000180C013900000000001008013900000000041044001300000000000044007F00000000000034007F
          else
            0x8841008002B0000000000105C001F00000000C6180C00170000000000000C02AB0000000000000802AB0000000000104400290000000006181400290000000000000C02A50000000000000802A50000000884101400110000000000281C00350000000000001C02A10000000000000802A100000008C61814000500000000002834001D00000000000074003D0000000000102C003D00000000001014008B00000000000034008B0000000000003400DF0000000000100C00DF0000000000100C01070000000000001C01070000000000381C00250000000084180C00250000000884180C00130000000000004C00670000000000004400670000000004183400110000000084100C003B0000000000007C003B0000000000007C00430000000004101400430000000004282C000D00000000001834002F0000000000000C02950000000000000802950000000084381C00070000000006181C001D0000000000000C029300000000000008029300000000001008016F00000000000014016F0000000000281400490000000004180C00490000000000100C01010000000000001C01010000000000381C002900000008841008002900000000042814001D0000000000007400430000000006180C00430000000004100C006D0000000084100800590000000000004C00590000000000284C00130000000000101400830000000000100802590000000000000C02590000000000000C028D00000000000008028D0000000000100802570000000000000C02570000000000181400A3
        else
          if t < 23 then
            0x4180C004F0000000004100C00970000000000003400970000000000003400B50000000004100800B50000000000100C00E90000000000181C00610000000000004C00610000000004104C00130000000884100C001D0000000000180C01150000000000001C01150000000000101C00670000000000102C00430000000000182C003B0000000000000C02CF0000000000000802CF0000000000100802870000000000000C02870000000000180C01670000000000100801670000000000100802810000000000000C02810000000000000C02C50000000000000802C50000000004101400470000000006180C00470000000000180C01610000000000100801610000000000101C00650000000006381C000D0000000000000C02BD0000000000000802BD00000008842814000700000000001814007F0000000000180C015B00000000001008015B00000000001014009500000000000034009500000000005834000D0000000086181C000B0000000000101C006B00000000000044006B0000000000184400250000000084181400170000000000101400A70000000000002C00A70000000000002C00AD0000000004100800AD0000000000104C00250000000006182C00130000000000000C02B30000000000000802B300000000001044002B00000000002844001700000000CA281400050000000000100C00E300000248841008000B000000000A281C000B0000000000181C00590000000004100C007100000000041008017500000000000014017500000000061814002B
          else
            0x802EF0000000000101C006D0000000000281C003B0000000CC6181400050000000004180C00530000000000102C00490000000000002C00E50000000000180C00E50000000884100C001F0000000884101400130000000000001402A10000000000000C02A10000000084180C002900000000001008018D00000000000014018D0000000000001402E70000000000000802E70000004CC6180C00030000000000184C00250000000000009400350000000004101C00350000000084281C000B0000000000182C003D0000000000000C02E30000000000000802E30000000004100800DF0000000000180C00DF0000000000185C001D0000004884100800170000000084101400250000000006281C00130000000000000C02DD0000000000000802DD0000000084102C00110000000006183400110000000000181400830000000004101400490000000884101C000D0000000006181C001F0000000000000C02D70000000000000802D70000000000101C00710000000000004400710000000000582C00110000000084182C000B0000000086281C00070000000000383400170000000000003400F10000000000100C00F10000024884180C00050000000000282C00250000000000002C00EF0000000000100C00EF0000000004183400130000000000004C006D00000000000044006D0000000084181C00110000000084100C003D0000000000007C003D00000000002834001F0000000886180C000D0000000084100C004700000000000074004700000000000074004F
    else
      if t < 28 then
        if t < 26 then
          if t < 25 then
            0x1014009D0000000000100C01250000000000001C01250000000000384400110000000004104400170000000086180C001D0000000000181C006B0000000000004C006B0000000000104C002900000008841814000D0000000000182C00430000000000002C01850000000000100801850000000004181C00250000000000185C001F0000000000005C00610000000084100800610000000000100801A30000000000001401A30000000000001403050000000000000803050000000004100C00A70000000000003400A70000000000003400C10000000004100800C10000000084180C002B00000000001814008B0000000000001403010000000000000803010000524884100800030000000006282C000D0000000000002C017F00000000001008017F0000000004180C00650000000000004C00650000000000004C007F0000000004100C007F0000000086181400110000000000281400590000000000005C00590000000004182C00170000000000101400A30000000000003400A30000000000003400BF0000000004100800BF0000004884101C000700000000C6181C000B0000000000000C02F90000000000000802F900000000001034003B0000000000183400350000000000000C02F50000000000000802F500000000041034001D0000000000007400530000000000281400530000000886281400050000004886180C00070000000000381C002B000000000000AC002F00000008841008002F00000000042814001F0000000000181400890000000000000C02EF
          else
            0x803370000000004100800F10000000000180C00F10000000000000C033500000000000008033500000000841014002B000000000000AC0035000000000000A400350000000084101400290000000086181C000D0000000000181C00710000000000004C00710000000000104C002B0000004884100C001100000000062814001D00000000000014032B00000000000008032B0000000000100C010F0000000000181C00670000000000001C032900000000000008032900000048C6180C00050000000000182C00470000000000007C004700000000041034001F0000000000100C010D0000000000180C01330000000000001C01330000000004281C00170000000000102C004F0000000006180C004F0000000000180C01910000000000100801910000000004102C00250000000000002C00E90000000000180C00E90000000004181400350000000084101C001D0000000000001C01AF0000000000001401AF0000024884101400050000000084100C00430000000000181C00650000000000281C003D00000000001034003D0000000004180C005900000000061814002F00000000000014031D00000000000008031D0000004884180C000B0000000006183400130000000000003400C50000000004100800C500000000001044002F0000000000184400290000000000000C031300000000000008031300000000041014004F000000000A281400110000000000004400830000000004100C00830000000084181C00130000000000001C01A50000000000001401A5
        else
          if t < 27 then
            0x84180C002F0000000000100801B70000000000001401B700000000C6181400110000000000100C011B0000000004101C003D0000000000381C002F000000000000BC00350000000884100800350000000000100C01190000000006182C00170000000000002C00D30000000004100800D30000000000101400AD0000000000181400970000000000180C01A50000000000100801A50000000004100800FB0000000000180C00FB00000000C6180C001D00000000001074001D0000000084281400110000000000181400950000000000000C03470000000000000803470000000004382C000B0000000000281C00530000000006180C00530000000086180C001F00000000042834000D00000000005834001100000000000044008B0000000004100C008B0000004884181400070000000000282C00290000000000002C01150000000000100C01150000000084100C00490000000000007400490000000000382C001D0000000084102C00130000000884180C00170000000000181400AD0000000000003400AD00000248841008000D0000000000100802E70000000000000C02E70000000000000C033D00000000000008033D00000000041014005300000000C6281C00070000000000000C033B00000000000008033B0000000004101C003B0000000000384400130000000000004400890000000004100C008900000000862814000B0000000000284C00170000000000005C00670000000084100800670000000004381C001100000000001844002B0000000000000C0337
          else
            0x48841014000B0000000000104C002F0000000000184C00290000000000000C0371000000000000080371000000008A281400070000000000282C002B0000000000582C00130000000004104C00170000000000100801CD0000000000001401CD0000000000281400610000000004180C00610000000886181C00070000000000001C01C90000000000001401C900000000841814001D00000008841008003D00000000000094003D0000000006181C00250000000004184400110000000000100801BB0000000000001401BB00000000000014036D00000000000008036D0000124884180C00030000000006281C00170000000000005C006D00000000841008006D0000000004181C00290000000000181400B30000000000003400B30000000000103400430000000084101C001F00000000062814001F0000000000000C035F00000000000008035F0000000000100803050000000000000C03050000000000180C01AF0000000000100801AF0000000004100801010000000000180C01010000000000000C035B00000000000008035B0000000000100803010000000000000C03010000000000000C03590000000000000803590000000004101400650000000000005C00650000000000005C006B00000000841008006B0000000084182C000D000000000A281C000D0000000000001C035500000000000008035500000000861814001300000000001834003B00000000000094003B0000000000105C00250000000004100801370000000000001C01370000000000181C006D
      else
        if t < 30 then
          if t < 29 then
            0x4100800E30000000000100801DF0000000000001401DF00000000000014038B00000000000008038B0000004884100C00130000000000185C00250000000000005C007100000000841008007100000000001034004700000000000034010D0000000000180C010D0000000004181C002B0000000000101C00830000000000004C0083000000000A281400130000004886181400050000000000107C001F0000000000007C00490000000000182C00490000000004102C00290000000884101400170000000000281C00430000000006381C00110000000000104400350000000000100801D30000000000001401D300000000002834002500000000041834001700000048841008001D0000000000007400590000000006180C00590000000004100C00950000000000101400B500000000002844001D00000000001844002F00000008C6180C000B0000000084281C000D0000000000001C031D0000000000000C031D0000000884100C002500000000001074001F0000000000382C001F0000000000002C01C10000000000100801C100000000041814003B0000000000180C014B0000000000001C014B0000124884100800070000000000101400B30000000006181400350000000000000C03770000000000000803770000000004100801070000000000180C010700000000001834003D00000000841034001100000000041014005900000000001814009D0000000000000C03730000000000000803730000000000101C007F0000000000001C01CF0000000000001401CF
          else
            0x105C002900000000001034004900000000062834000D0000000000000C03AD0000000000000803AD00000000041044001D00000000001874001D0000000000000C03A90000000000000803A900000000841014002F00000000002844001F00000000C6180C001F0000004884180C000D0000000000101C00890000000000281C00470000000000181400A70000000000100C01370000000884101C00110000000000384C00130000000000184C002B00000000841814001F0000000004101C00430000000000001C01EB0000000000001401EB0000000004282C00110000000004180C00670000000000180C015D0000000000001C015D0000000004381C001300000000041008010F0000000000180C010F0000000000000C03A10000000000000803A100000000001008032B0000000000000C032B0000000000180C01CF0000000000100801CF0000000004281400250000000000001403290000000000000C03290000000884181C000B0000000000100801E70000000000001401E70000000000001403970000000000000803970000000000100C013300000000C6181C000D0000000000003400E50000000004100800E50000000886180C00110000000006382C000B0000000000002C01C90000000000100801C90000000084100C004F0000000000007C004F0000000000007C00530000000000102C00530000000000100C01510000000000001C01510000000000001C038F00000000000008038F00000000041814003D00000000C62814000B0000000000002C00E3
        else
          if t < 31 then
            0x803CB00000000001008036D0000000000000C036D0000000CC6180C000B0000000884102C000B0000000000101C008B00000000CA281400070000000000000C03C70000000000000803C70000000004281C001D0000000000007400610000000006180C00610000000084181C00170000000000102C006700000000002814006700000000002814006B0000000004180C006B0000000884100C0029000000000000A400430000000000009400430000000004103400250000000000100C016F0000000000001C016F00000000003834001D0000000004182C001D0000124884100C00050000000000281C00490000000000381C00350000000084180C00350000000004101400610000000000282C002F0000000000182C004F0000000000100C013D0000000000101C00950000000000004400950000000000004400C10000000000101400C100000008C6181400070000000000183400430000000000003400EF0000000004100800EF00000000001044003B0000000006184400110000000000000C03B90000000000000803B90000000000101400BF00000000C6181400130000000000000C03B30000000000000803B30000000000102C006500000000002814006500000000061814003B00000008841008003B00000000001044003D000000000000A4003D0000000006181C00290000000004100C009D0000000084281400130000000000001403550000000000000C03550000000000100C01390000000004102C002B000000000000AC003B000000000000A4003B
          else
            if t < 32 then
              0x100801F30000000004181400470000000000009400470000000000009400530000000084100C0053000000000418140043000000000A381C000B0000000000002C014B0000000000100C014B0000000000100C017B0000000000001C017B0000000000001C03E50000000000000803E500000008861814000B0000000000182C00590000000000007C005900000048841008001F0000004884281400050000000000181400B50000000000000C03DF0000000000000803DF00000000001008020B00000000000014020B0000000000283400290000000084103400130000000004101C00470000000006181C002B0000000000000C03D70000000000000803D70000000000104C00350000000000184400350000000000180C01EB0000000000100801EB0000000000101400C70000000000285C00170000000006183400170000000004180C006D0000000000101400C50000000000284C001D00000000001874001F0000000004100C00A30000000000105C002B0000000000005C00970000000000004400970000000004184400130000000004181C002F0000000000001C020900000000000014020900000000862814000D00000000841008008B0000000000004C008B0000000000184C002F00000248C6180C00030000000084100800890000000000004C00890000000000583400130000000000102C00590000000884281C00070000000000181C007F0000000000000C03D10000000000000803D10000000004100801250000000000180C01250000000000000C03CB
            else
              0x2C01F3

/-- Occasional smaller candidates supported on two or more old primes. -/
private def extra (i : ℕ) : List ℕ :=
  if i = 31 then [24] else
  if i = 63 then [48, 54] else
  if i = 151 then [144] else
  if i = 155 then [144, 162] else
  if i = 455 then [432] else
  if i = 459 then [432] else
  if i = 911 then [864] else
  if i = 1031 then [972] else
  if i = 1187 then [1152] else
  if i = 1335 then [1296] else
  []

/-! Certify the small primes just once by crossing out all proper multiples
of 2 through 100. The bit for the divisor itself has to be removed. -/

private def sieve : ℕ → ℕ
  | 0 => 0
  | k+1 => sieve k ||| (multiples (k+2) 10001 ^^^ 2^(k+2))

private def SmallPrime (p : ℕ) : Prop :=
  2 ≤ p ∧ p < 10001 ∧ (sieve 99).testBit p = false

private instance (p : ℕ) : Decidable (SmallPrime p) := by
  unfold SmallPrime
  infer_instance

private lemma sieve_bit {p : ℕ} (hp : p < 10001) (k : ℕ) :
    (sieve k).testBit p = true ↔ ∃ m, 2 ≤ m ∧ m ≤ k+1 ∧ m ≠ p ∧ m ∣ p := by
  induction k with
  | zero =>
    simp only [sieve, Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨m,h,h',_⟩
    omega
  | succ k ih =>
    have one : (multiples (k+2) 10001 ^^^ 2^(k+2)).testBit p = true ↔
        k+2 ≠ p ∧ k+2 ∣ p := by
      rw [Nat.testBit_xor, Nat.testBit_two_pow]
      by_cases e : k+2 = p
      · have h := (multiples_bit (show 0 < k+2 by omega) hp).mpr (dvd_of_eq e)
        rw [h]; simp [e]
      · simp [e, multiples_bit (show 0 < k+2 by omega) hp]
    rw [sieve, Nat.testBit_or, Bool.or_eq_true, ih, one]
    constructor
    · rintro (⟨m,h,h',e,d⟩ | ⟨e,d⟩)
      · exact ⟨m,h,by omega,e,d⟩
      · exact ⟨k+2,by omega,le_rfl,e,d⟩
    · rintro ⟨m,h,h',e,d⟩
      by_cases he : m = k+2
      · subst m
        exact .inr ⟨e,d⟩
      · exact .inl ⟨m,h,by omega,e,d⟩

private lemma prime_bit {p : ℕ} (hp : p.Prime) (lim : p < 10001) :
    (sieve 99).testBit p = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨m,hm,_,hne,hd⟩ := (sieve_bit lim _).mp h
  exact (Nat.prime_def_lt'.mp hp).2 m hm
    (lt_of_le_of_ne (Nat.le_of_dvd hp.pos hd) hne) hd

private lemma SmallPrime.prime {p : ℕ} (h : SmallPrime p) : p.Prime := by
  obtain ⟨h2,lim,hbit⟩ := h
  refine Nat.prime_def_le_sqrt.mpr ⟨h2, ?_⟩
  intro m hm le hd
  have sq := Nat.le_sqrt.mp le
  have m100 : m ≤ 100 := by nlinarith
  have e : m ≠ p := by nlinarith
  have := (sieve_bit lim 99).mpr ⟨m,hm,m100,e,hd⟩
  rw [hbit] at this
  contradiction

private def unpack : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | k+1, j, v =>
    if v = 0 then [] else
    let width := (17+j)/j
    v % 2^width :: unpack k (j+1) (v / 2^width)

private def factors (i : ℕ) : List ℕ :=
  unpack 18 1 ((lookup (i / 64) >>> (72 * (i % 64))) % 2^72)

private def x (i : ℕ) : ℕ := (factors i).prod

/-- Powers of one old prime. The cutoff affects only completeness of the certificate. -/
private def towers (p c : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, a => if a < c then 2^a ||| towers p c k (a*p) else 0

private def singles (c : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => towers p c 20 p ||| singles c ps

private def used : ℕ → ℕ
  | 0 => 0
  | i+1 => used i ||| 2^x (i+1)

private def appeared : ℕ → ℕ
  | 0 => 0
  | i+1 => appeared i ||| pack (factors (i+1))

private def Debut (p a b c : ℕ) : Prop :=
  (c = 2*p ∧ 2 ∣ b ∧ ¬ 2 ∣ a) ∨
  (p ≤ 367 ∧ c = 3*p ∧ 3 ∣ b ∧ ¬ 3 ∣ a)

private instance (p a b c : ℕ) : Decidable (Debut p a b c) := by
  unfold Debut
  infer_instance

/-- The allowed bits in the first mask must all occur in the second mask. -/
private def Test (i U V : ℕ) : Prop :=
  let a := x (i-2)
  let b := x (i-1)
  let c := x i
  let fromPrev := crosses c (factors (i-1))
  let blocked := (1:ℕ) ||| U ||| crosses c (factors (i-2)) ||| singles c (factors (i-1)) ||| pack (extra i)
  (∀ p ∈ factors i, SmallPrime p) ∧
  0 < c ∧ U.testBit c = false ∧ 1 < Nat.gcd c b ∧ Nat.gcd c a = 1 ∧
  (∃ p ∈ factors i, ¬ p ∣ b) ∧
  (∀ m ∈ extra i, m ∣ b^20) ∧
  (fromPrev &&& blocked) = fromPrev ∧
  (∀ p ∈ factors i, 2 < p → p ≠ 7 → V.testBit p = false → Debut p a b c)

private instance (i U V : ℕ) : Decidable (Test i U V) := by
  unfold Test
  infer_instance

/-- Force a closed numeral at each iteration so prior bitmap calculations can be discarded. -/
private def num (v : ℕ) (f : ℕ → Bool) : Bool :=
  match v with
  | 0 => f 0
  | n+1 => f (n+1)

private lemma num_eq (v : ℕ) (f : ℕ → Bool) : num v f = f v := by cases v <;> rfl

private def scan (stop finishU finishV : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, u, v => (u == finishU && v == finishV)
  | k+1, u, v =>
    let i := stop - k
    decide (Test i u v) &&
      num (u ||| 2^x i) fun u' =>
      num (v ||| pack (factors i)) fun v' =>
      scan stop finishU finishV k u' v'

/-! Soundness of the exclusions in a row. -/

private lemma tower_miss {q m p t : ℕ} (hq : q.Prime) (hm : q ∣ m)
    (hp : ¬ q ∣ p) (ht : ¬ q ∣ t) (c k : ℕ) :
    (towers p c k t).testBit m = false := by
  induction k generalizing t with
  | zero => simp [towers]
  | succ k ih =>
    rw [towers]
    split
    · have hne : t ≠ m := by rintro rfl; contradiction
      rw [Nat.testBit_or, Nat.testBit_two_pow_of_ne hne, ih (fun h => (hq.dvd_mul.mp h).elim ht hp)]
      rfl
    · simp

private lemma singles_miss {q m c : ℕ} (hq : q.Prime) (hm : q ∣ m) (l : List ℕ)
    (h : ¬ q ∣ l.prod) : (singles c l).testBit m = false := by
  induction l with
  | nil => simp [singles]
  | cons p l ih =>
    rw [List.prod_cons, hq.dvd_mul, not_or] at h
    rw [singles, Nat.testBit_or, tower_miss hq hm h.1 h.1, ih h.2]
    rfl

/-- A smaller legal choice would require a bit that none of the exclusion
masks has. Only the lagging term and the previous term need to be factored. -/
private lemma minimal {a b c u m : ℕ} {ls ps es : List ℕ}
    (ha : a = ls.prod) (hb : b = ps.prod)
    (hl : ∀ p ∈ ls, p.Prime) (hp : ∀ p ∈ ps, p.Prime)
    (he : ∀ j ∈ es, j ∣ b^20)
    (cover : (crosses c ps &&&
      ((1:ℕ) ||| u ||| crosses c ls ||| singles c ps ||| pack es)) = crosses c ps)
    (pos : 0 < m) (unused : u.testBit m = false)
    (shares : 1 < Nat.gcd m b) (avoids : Nat.gcd m a = 1)
    (fresh : ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ ¬ q ∣ b) :
    c ≤ m := by
  subst a b
  by_contra! hm
  obtain ⟨q,hq,hqm,hqb⟩ := fresh
  have prev := (crosses_bit hp hm).mpr
    (fun h => (ne_of_gt shares) (Nat.coprime_iff_gcd_eq_one.mp h))
  have lag : (crosses c ls).testBit m = false := by
    apply Bool.eq_false_iff.mpr
    rw [ne_eq, crosses_bit hl hm]
    exact not_not.mpr (Nat.coprime_iff_gcd_eq_one.mpr avoids)
  have mix : (pack es).testBit m = false := by
    apply Bool.eq_false_iff.mpr
    rw [ne_eq, pack_bit]
    exact fun h => hqb (hq.dvd_of_dvd_pow (hqm.trans (he m h)))
  have z : Nat.testBit 1 m = false := Nat.testBit_two_pow_of_ne (ne_of_lt pos)
  have e := congrArg (fun t : ℕ => t.testBit m) cover
  simp only [Nat.testBit_and, Nat.testBit_or, prev, lag, mix, singles_miss hq hqm ps hqb,
    z, unused] at e
  contradiction

/-! Recover the ordinary row statements from the streaming checker. -/

private lemma scan_sound {stop k U V : ℕ} (hk : k ≤ stop)
    (h : scan stop U V k (used (stop-k)) (appeared (stop-k)) = true) :
    used stop = U ∧ appeared stop = V ∧
    ∀ i : ℕ, stop-k < i → i ≤ stop → Test i (used (i-1)) (appeared (i-1)) := by
  induction k with
  | zero =>
    simp only [Nat.sub_zero, scan, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1,h.2, fun i lo hi => by omega⟩
  | succ k ih =>
    have step : stop-k = stop-(k+1)+1 := by omega
    have u : used (stop-k) = used (stop-(k+1)) ||| 2^x (stop-k) := by
      rw [step, used]
    have v : appeared (stop-k) = appeared (stop-(k+1)) ||| pack (factors (stop-k)) := by
      rw [step, appeared]
    simp only [scan, num_eq, Bool.and_eq_true, decide_eq_true_eq, ← u, ← v] at h
    obtain ⟨hu,hv,go⟩ := ih (by omega) h.2
    refine ⟨hu,hv,?_⟩
    intro i lo hi
    rcases eq_or_ne i (stop-k) with e | e
    · subst i
      rw [show stop-k-1 = stop-(k+1) by omega]
      exact h.1
    · exact go i (by omega) hi

private lemma used_bit (n m : ℕ) :
    (used n).testBit m = true ↔ ∃ j, 1 ≤ j ∧ j ≤ n ∧ x j = m := by
  induction n with
  | zero =>
    simp only [used, Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨j,hj,hj',_⟩
    omega
  | succ n ih =>
    rw [used, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih]
    constructor
    · rintro (⟨j,hj,hj',h⟩ | h)
      · exact ⟨j,hj,by omega,h⟩
      · exact ⟨n+1,by omega,le_rfl,h⟩
    · rintro ⟨j,hj,hj',h⟩
      by_cases e : j = n+1
      · subst j
        exact .inr h
      · exact .inl ⟨j,hj,by omega,h⟩

private lemma appeared_dvd {n p : ℕ} (h : (appeared n).testBit p = true) :
    ∃ j, 1 ≤ j ∧ j ≤ n ∧ p ∣ x j := by
  induction n with
  | zero => simp [appeared] at h
  | succ n ih =>
    rw [appeared, Nat.testBit_or, Bool.or_eq_true, pack_bit] at h
    rcases h with h|h
    · obtain ⟨j,hj,hj',e⟩ := ih h
      exact ⟨j,hj,by omega,e⟩
    · exact ⟨n+1,by omega,le_rfl,List.dvd_prod h⟩

private def Certified (N : ℕ) : Prop :=
  ∀ i : ℕ, 3 ≤ i → i ≤ N → Test i (used (i-1)) (appeared (i-1))

private lemma factors_prime {N i : ℕ} (h : Certified N) (lo : 1 ≤ i) (hi : i ≤ N) :
    ∀ p ∈ factors i, p.Prime := by
  by_cases h3 : 3 ≤ i
  · exact fun p hp => ((h i h3 hi).1 p hp).prime
  have : i = 1 ∨ i = 2 := by omega
  rcases this with rfl|rfl <;> decide +kernel

private theorem actual {N : ℕ} (h : Certified N) (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ N) :
    A336957 i = x i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases small : i ≤ 2
    · have h12 : i = 1 ∨ i = 2 := by omega
      rcases h12 with rfl|rfl
      · rw [A336957_one]; decide +kernel
      · rw [A336957_two]; decide +kernel
    have a := ih (i-2) (by omega) (by omega) (by omega)
    have b := ih (i-1) (by omega) (by omega) (by omega)
    obtain ⟨hp,hc,hu,hg,hl,⟨q,hq,hqb⟩,he,hcover,_⟩ := h i (by omega) hi
    apply le_antisymm
    · have new : ∀ j, 1 ≤ j → j ≤ i-1 → A336957 j ≠ x i := by
        intro j hj hj' eq
        rw [ih j (by omega) hj (by omega)] at eq
        have := (used_bit (i-1) (x i)).mpr ⟨j,hj,hj',eq⟩
        rw [hu] at this
        contradiction
      have bound := A336957_le_candidate (k := i-1) (by omega) hc new
        (by rw [b]; exact hg) (by rw [show i-1-1 = i-2 by omega, a]; exact hl)
        (hp q hq).prime (List.dvd_prod hq) (by rw [b]; exact hqb)
      rwa [Nat.sub_add_cancel lo] at bound
    · obtain ⟨pos,inj,adj⟩ := A336957_valid
      obtain ⟨share,avoid⟩ := adj i (by omega)
      rw [b] at share
      rw [a] at avoid
      have fresh := A336957_has_new_prime (i-1) (by omega)
      rw [Nat.sub_add_cancel lo, b] at fresh
      have notused : (used (i-1)).testBit (A336957 i) = false := by
        apply Bool.eq_false_iff.mpr
        intro e
        obtain ⟨j,hj,hj',heq⟩ := (used_bit _ _).mp e
        rw [← ih j (by omega) hj (by omega)] at heq
        have := inj (show j ∈ {n : ℕ | 1 ≤ n} from hj) (show i ∈ {n : ℕ | 1 ≤ n} from lo) heq
        omega
      exact minimal (ls := factors (i-2)) (ps := factors (i-1)) rfl rfl
        (factors_prime h (by omega) (by omega)) (factors_prime h (by omega) (by omega))
        he hcover (pos i lo) notused share avoid fresh

private def Includes (N B : ℕ) : Prop :=
  (2^(B+1)-1) &&& ((3:ℕ) ||| sieve 99 ||| appeared N) = 2^(B+1)-1

private instance (N B : ℕ) : Decidable (Includes N B) := by
  unfold Includes
  infer_instance

private lemma passed {N B p : ℕ} (h : Includes N B) (hB : B ≤ 10000)
    (hp : p.Prime) (ple : p ≤ B) : (appeared N).testBit p = true := by
  have bit := prime_bit hp (by omega)
  have hp2 := hp.two_le
  have low : Nat.testBit 3 p = false := by
    rw [show (3:ℕ) = 2^2-1 by decide, Nat.testBit_two_pow_sub_one, decide_eq_false_iff_not]
    omega
  unfold Includes at h
  have hbit := congrArg (fun x : ℕ => x.testBit p) h
  have e : p < B+1 := by omega
  simpa only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one, decide_eq_true e,
    bit, low, Bool.true_and, Bool.false_or] using hbit

/-- The checked data identify the actual cofactor and the relevant two predecessors. -/
private theorem certified_debut {N B : ℕ} (h : Certified N) (hc : Includes N B)
    (limit : B ≤ 10000) {p i : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hp7 : p ≠ 7)
    (ple : p ≤ B) (hi : 3 ≤ i) (hd : p ∣ A336957 i)
    (first : ∀ j, 1 ≤ j → j < i → ¬ p ∣ A336957 j) :
    Debut p (A336957 (i-2)) (A336957 (i-1)) (A336957 i) := by
  have within : i ≤ N := by
    by_contra! hN
    obtain ⟨j,hj,hj',dvd⟩ := appeared_dvd (passed hc limit hp ple)
    exact first j hj (by omega) (by rwa [actual h j hj hj'])
  have hnew : (appeared (i-1)).testBit p = false := by
    apply Bool.eq_false_iff.mpr
    intro e
    obtain ⟨j,hj,hj',dvd⟩ := appeared_dvd e
    exact first j hj (by omega) (by rw [actual h j hj (by omega)]; exact dvd)
  rw [actual h i (by omega) within] at hd
  have member : p ∈ factors i := by
    obtain ⟨q,hq,d⟩ := (Nat.prime_iff.mp hp).dvd_prod_iff.mp
      (show p ∣ (factors i).prod from hd)
    have hq' := factors_prime h (by omega) within q hq
    rwa [(Nat.prime_dvd_prime_iff_eq hp hq').mp d]
  rw [actual h (i-2) (by omega) (by omega), actual h (i-1) (by omega) (by omega),
    actual h i (by omega) within]
  obtain ⟨_,_,_,_,_,_,_,_,deb⟩ := h i hi within
  exact deb p member hp2 hp7 hnew

/-! A checkpoint gives the exact sets of used values and observed primes.
Checking the output of each block allows the next one to start with literals. -/
private def Marked (n u v : ℕ) : Prop :=
  Certified n ∧ used n = u ∧ appeared n = v

private lemma advance {a b u v s t : ℕ} (hab : a ≤ b)
    (verified : scan b s t (b-a) u v = true) (ha : Marked a u v) : Marked b s t := by
  have go := scan_sound (U := s) (V := t) (stop := b) (k := b-a) (by omega)
  rw [show b-(b-a) = a by omega, ha.2.1, ha.2.2] at go
  obtain ⟨hu,hv,rows⟩ := go verified
  refine ⟨?_,hu,hv⟩
  intro i hlo hhi
  by_cases e : i ≤ a
  · exact ha.1 i hlo e
  · exact rows i (by omega) hhi

private lemma start : Marked 2 6 4 := by
  refine ⟨?_,by decide +kernel,by decide +kernel⟩
  intro i lo hi
  omega

private def u256 : ℕ := 0x200000020008000000008000000000000000000000008000008000A88008020020002220000802200A80A0088082220A00208228B28A8822AA8CA09A4F38F7F57DD77FF7FF5D7FD7DD77DF5FF5F65DFDD75DFDF57D76D7DD75DE5574D446
private def v256 : ℕ := 0x800228A20208828828208A20A08A28AC
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private lemma to256 : Marked 256 u256 v256 := by
  refine advance (a := 2) (by decide) ?_ start
  decide +kernel

private def u512 : ℕ := 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000020000000000000000000000000000000002000000000000000000800A00000000008200000020000000000000008000000000000008008000002000000002000000000800088202220820000820008000000000020028000008808222288220A0888A2A288AA828A20AA28A08A3838A3E8A0A29AB28AE8A1FACB77F77F7FF75DFDF77D7FD7FDFDDFDF77DF7D7DD77DF7FFDD77FFDDF5DF5F7CF7F57DD77FF7FF5D7FD7DD77DF5FF5F65DFDD75DFDF57D76D7DD75DE5574D446
private def v512 : ℕ := 0x8028228800800A28028208820A00A08800228A20208828828208A20A08A28AC
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private lemma to512 : Marked 512 u512 v512 := by
  refine advance (a := 256) (by decide) ?_ to256
  decide +kernel

private def u768 : ℕ := 0x8000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020028000000000000000000000000000000000000000000000000020000000000000000000000200008000002000000000000000002000000200000000000020080000000000008020008008000000002000100200000000000800A00800000008A000000A80040000A00020080A21822AAA8A08A0AA282A8288BA8A2A28A638B8A288A8AA2A22EAAE208AAA208AA82AC60AE0EA9AA3AB9CB88F3A67DD7F7FDFDFF7F7DDFFD7DF75FF7DF5DF7D7DF7FDF5F7DFF7DFFDF5FEDF77F77F7FF75DFDF77D7FD7FDFDDFDF77DF7D7DD77DF7FFDD77FFDDF5DF5F7CF7F57DD77FF7FF5D7FD7DD77DF5FF5F65DFDD75DFDF57D76D7DD75DE5574D446
private def v768 : ℕ := 0x808228020800228800200A20A08208028228800800A28028208820A00A08800228A20208828828208A20A08A28AC
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private lemma to768 : Marked 768 u768 v768 := by
  refine advance (a := 512) (by decide) ?_ to512
  decide +kernel

private def u1024 : ℕ := 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000080000000002000000000000000008000000000000000000000000000000000080002000000000000000000000000000000000000000000000000000200000000000000000002000800000000000000000000000002A0000000020000020028000020000000800088008000000000000000000000000002020000000108000000000008200008200102000002000A000000220000002001200001000222822000A20820AA8AA08A88A8C28A22AAAA3382AA208A0A20AAAA3A8AA8A0A288BA8A8A28AA2E6A82AAAA8A28B8A2D862AAA8A1AF0AB387AC288BF9F3F79E77CFDF7DDFDFF7F77FFFF75DFFF75DFFD7FD75FF5FFDFF7FFDDFDDF7F77DD7F7FDFDFF7F7DDFFD7DF75FF7DF5DF7D7DF7FDF5F7DFF7DFFDF5FEDF77F77F7FF75DFDF77D7FD7FDFDDFDF77DF7D7DD77DF7FFDD77FFDDF5DF5F7CF7F57DD77FF7FF5D7FD7DD77DF5FF5F65DFDD75DFDF57D76D7DD75DE5574D446
private def v1024 : ℕ := 0x8808008A20208828028020220208820808228020800228800200A20A08208028228800800A28028208820A00A08800228A20208828828208A20A08A28AC
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private lemma to1024 : Marked 1024 u1024 v1024 := by
  refine advance (a := 768) (by decide) ?_ to768
  decide +kernel

private def u1280 : ℕ := 0x8000000000000080000000000000000000080000000000000000200000000008000000000000000000000000000000000000000000000000000000080000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000002008002000008000000000000000002000000000200000000080000200000000000080080002000002000000000000000008000000000000000A0002000800008000008000200000200000000000000000000000000000000000000000000020000008000000A00000A000800000080000200000000000002A00000010200080200A80000200000008000A800800010208008000220000020028282200000A98A0828AA08228AA8228AAAA9AA28288288BAA20A22A288A2AA2A2BA6AA29820AA2AA2822A29822AA8AA2AAA8ECC28AABAABA3383AA208A1A21FEAA7ADFFDF5F7DDFFDFDF7DFF7F7FD7FFFFDF7DFDF7DD77FFFDF5FF5FF7D7ED7DDFFDF7F7DF77DFDF7DDFDFF7F77FFFF75DFFF75DFFD7FD75FF5FFDFF7FFDDFDDF7F77DD7F7FDFDFF7F7DDFFD7DF75FF7DF5DF7D7DF7FDF5F7DFF7DFFDF5FEDF77F77F7FF75DFDF77D7FD7FDFDDFDF77DF7D7DD77DF7FFDD77FFDDF5DF5F7CF7F57DD77FF7FF5D7FD7DD77DF5FF5F65DFDD75DFDF57D76D7DD75DE5574D446
private def v1280 : ℕ := 0xA20828208020A08200820000A00208808808008A20208828028020220208820808228020800228800200A20A08208028228800800A28028208820A00A08800228A20208828828208A20A08A28AC
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private lemma to1280 : Marked 1280 u1280 v1280 := by
  refine advance (a := 1024) (by decide) ?_ to1024
  decide +kernel

private def u1536 : ℕ := 0x8000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000080000000000000000000080000000000000000200000000008000000000000000008000000000000000000000000000000000000080000000000000000208000000000000000000000000000002000000000000000000000000000000000800000200000020000000080200800000000000000000000000000002008012000008000000000000008002000000000200000020080000200000000008080080002000002000000080000200008000018000010000A0002008A0000A00000800020200020000010100000000002000000000000000800000000202000000A000080A02000A0A0800000880020A0200022822A022A288208B2A208A2A28AAAAA0AAA82AA28A28AA8AA08238AA82AAA2A2AB2A8AA8328AAAA28A28A9AA0AA8BA08AA8AAC228AAAA9AA28388688BBA66A22E288A7AA2E3BA6EE7DD75FF7FF7D77F7DD77FFDFF7FFFDFDD7DFFFFFFF77D7FF75DF5F75FFFF7FDFFDF5F7DDFFDFDF7DFF7F7FD7FFFFDF7DFDF7DD77FFFDF5FF5FF7D7ED7DDFFDF7F7DF77DFDF7DDFDFF7F77FFFF75DFFF75DFFD7FD75FF5FFDFF7FFDDFDDF7F77DD7F7FDFDFF7F7DDFFD7DF75FF7DF5DF7D7DF7FDF5F7DFF7DFFDF5FEDF77F77F7FF75DFDF77D7FD7FDFDDFDF77DF7D7DD77DF7FFDD77FFDDF5DF5F7CF7F57DD77FF7FF5D7FD7DD77DF5FF5F65DFDD75DFDF57D76D7DD75DE5574D446
private def v1536 : ℕ := 0x808820808020200808220028208A00800A20828208020A08200820000A00208808808008A20208828028020220208820808228020800228800200A20A08208028228800800A28028208820A00A08800228A20208828828208A20A08A28AC
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private lemma to1536 : Marked 1536 u1536 v1536 := by
  refine advance (a := 1280) (by decide) ?_ to1280
  decide +kernel

private def u1792 : ℕ := 0x800000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000200000000000000000000000000000000000200000000000000000000000000800000000000000020000000000000000000000000000000000000008000800000000000028000000000000000000008000080020000200020000000002800000000000000000800000000000000000000000002000000000008000000000000000020800000000000000000000000000000200000000000000000000000000000000080000020800002000000008020080000001000100000008000000200200801201000800800000000020800200000000020000002008000020000080000808008000200002200000008080020000800083802081A000A000200AA2800A98A00A0A0202000A200A090100000222A0220820AAA8A0AA88A28A8822AA2A20AAA8A88228AA2A2AAA8A8AA08A0AAA82AA2A820AA8A2B8AAA2A82B8B3B208A2A28AAAAB0AAA83AAA8A28AA8AA08238AA83AAA2A2EB2A8AA8728BABF7DF7DFDFF5FFDFF5DFFDFFD77DFFFFDFF7D7DD7DDFFF77F77F7DDF7FF7F7FF7FF7DD75FF7FF7D77F7DD77FFDFF7FFFDFDD7DFFFFFFF77D7FF75DF5F75FFFF7FDFFDF5F7DDFFDFDF7DFF7F7FD7FFFFDF7DFDF7DD77FFFDF5FF5FF7D7ED7DDFFDF7F7DF77DFDF7DDFDFF7F77FFFF75DFFF75DFFD7FD75FF5FFDFF7FFDDFDDF7F77DD7F7FDFDFF7F7DDFFD7DF75FF7DF5DF7D7DF7FDF5F7DFF7DFFDF5FEDF77F77F7FF75DFDF77D7FD7FDFDDFDF77DF7D7DD77DF7FFDD77FFDDF5DF5F7CF7F57DD77FF7FF5D7FD7DD77DF5FF5F65DFDD75DFDF57D76D7DD75DE5574D446
private def v1792 : ℕ := 0x220008A20008028A00A00200800220220808820808020200808220028208A00800A20828208020A08200820000A00208808808008A20208828028020220208820808228020800228800200A20A08208028228800800A28028208820A00A08800228A20208828828208A20A08A28AC
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private lemma to1792 : Marked 1792 u1792 v1792 := by
  refine advance (a := 1536) (by decide) ?_ to1536
  decide +kernel

private def u2048 : ℕ := 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000800000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000080000000000000000000000000000000000000000000000000000000080000000000000000000000000000800000000000000820000000000000000000000000008000000020000000000000000000000000080020000000000002000000000008000000000000000000000000000802080000000000002800000000000000000000800008002000020002000000000280000000000000000080000000000000000820000000200000000000800000000000010022080020000000020000000000000000020000000000000000000020000000012008000002080000200000000A0200800080010001080000080000002002008012A30008028020800020228002000000800220000822880000A000008880880800828228288228A0A20AA2AA8AA08A8AAA83AA2AABA8A0A22A2A8AAAA2AABAA88A2A2AA288AAA28A2B8388A08A2AA8A23828AAAAA0AA88A28AC86AAA2A20AABCA88268BA2A2ABA8A8AA08A4AAA82BA2B860AE8A2B8AAA2AC2F8F7F31DF7F7DFFFFF5FFFD7FFFDF7DFFDFF5D77DFFD7FFF7F7FF7FDFFD77DFFFF7DF7DFDFF5FFDFF5DFFDFFD77DFFFFDFF7D7DD7DDFFF77F77F7DDF7FF7F7FF7FF7DD75FF7FF7D77F7DD77FFDFF7FFFDFDD7DFFFFFFF77D7FF75DF5F75FFFF7FDFFDF5F7DDFFDFDF7DFF7F7FD7FFFFDF7DFDF7DD77FFFDF5FF5FF7D7ED7DDFFDF7F7DF77DFDF7DDFDFF7F77FFFF75DFFF75DFFD7FD75FF5FFDFF7FFDDFDDF7F77DD7F7FDFDFF7F7DDFFD7DF75FF7DF5DF7D7DF7FDF5F7DFF7DFFDF5FEDF77F77F7FF75DFDF77D7FD7FDFDDFDF77DF7D7DD77DF7FFDD77FFDDF5DF5F7CF7F57DD77FF7FF5D7FD7DD77DF5FF5F65DFDD75DFDF57D76D7DD75DE5574D446
private def v2048 : ℕ := 0x20808208800208220200808800008A20008A20008028A00A00200800220220808820808020200808220028208A00800A20828208020A08200820000A00208808808008A20208828028020220208820808228020800228800200A20A08208028228800800A28028208820A00A08800228A20208828828208A20A08A28AC
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private lemma to2048 : Marked 2048 u2048 v2048 := by
  refine advance (a := 1792) (by decide) ?_ to1792
  decide +kernel

private theorem checked : Certified 2048 := to2048.1

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem enough : Includes 2048 1000 := by
  unfold Includes
  rw [to2048.2.2]
  decide +kernel

/-- Every odd prime up to 1000 other than 7 has a first multiple by position 2048.
Its cofactor is the available small prime, necessarily 2 above 367. -/
theorem first_multiple {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hp7 : p ≠ 7) (ple : p ≤ 1000) :
    ∃ j, 3 ≤ j ∧ j ≤ 2048 ∧ p ∣ A336957 j ∧
      (∀ t, 1 ≤ t → t < j → ¬ p ∣ A336957 t) ∧
      ∃ r : ℕ, r.Prime ∧ r ≤ 3 ∧ (367 < p → r = 2) ∧ A336957 j = r*p ∧
        r ∣ A336957 (j-1) ∧ ¬ r ∣ A336957 (j-2) := by
  classical
  obtain ⟨k,hk,hk',d⟩ := appeared_dvd (passed enough (by decide) hp ple)
  have dk : p ∣ A336957 k := by rwa [actual checked k hk hk']
  have hex : ∃ j, 1 ≤ j ∧ p ∣ A336957 j := ⟨k,hk,dk⟩
  let j := Nat.find hex
  obtain ⟨hj,dj⟩ : 1 ≤ j ∧ p ∣ A336957 j := Nat.find_spec hex
  have jle : j ≤ 2048 := (Nat.find_min' hex ⟨hk,dk⟩).trans hk'
  have hj3 : 3 ≤ j := by
    by_contra! h
    have cases : j = 1 ∨ j = 2 := by omega
    rcases cases with h1 | h2
    · rw [h1, A336957_one] at dj
      exact hp.not_dvd_one dj
    · rw [h2, A336957_two] at dj
      have := Nat.le_of_dvd (by decide : 0 < 2) dj
      omega
  have first : ∀ t, 1 ≤ t → t < j → ¬ p ∣ A336957 t :=
    fun t ht hlt hd => Nat.find_min hex hlt ⟨ht,hd⟩
  refine ⟨j,hj3,jle,dj,first,?_⟩
  rcases certified_debut checked enough (by decide) hp hp2 hp7 ple hj3 dj first with
      ⟨eq,d1,d2⟩ | ⟨small,eq,d1,d2⟩
  · exact ⟨2, Nat.prime_two, by decide, fun _ => rfl, eq, d1, d2⟩
  · exact ⟨3, Nat.prime_three, le_rfl, by omega, eq, d1, d2⟩

end EnotsSieve

theorem OMA.solution : OMA.R_oeis_a337648_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro p i lo hi hp h7 hi3 di first
  obtain ⟨j,hj,_,dj,earlier,r,hr,hr3,_,_,d1,d2⟩ :=
    EnotsSieve.first_multiple hp (by omega) h7 (by omega)
  have e : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · exact (earlier i (by omega) h di).elim
    · exact h
    · exact (first j (by omega) h dj).elim
  subst i
  exact ⟨r,hr,hr3,d1,d2⟩
