import OMAReductions.R_oeis_a007504_R1_H2_R1_H2_R1

-- Credit: @billylubanski, @drdedge, @Bondyboy2001, @julianibarz, @walterreade
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/75052d513a947d9e99329f4e3090210523d47813/proofs/oeis-a007504.R1.H2.R1.H1.lean
-- Source: https://oeis.org/A007504 (Zhi-Wei Sun's prime-sum conjecture).
-- Source: https://doi.org/10.5281/zenodo.24964154 (earlier numerical work by Smaran Reddy Damugatla).
-- Credit: @Bondyboy2001 for the statement, @julianibarz for R1, @walterreade for the split.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b8c6b65aba2aa72204085a6bb87c0125859b18a8/proofs/oeis-a007504.R1.H3.R1.H1.lean
-- Credit: @drdedge for the prime-table lemmas adapted below.
-- Credit: @billylubanski with Codex (GPT-6.3 Astra) for the bit sieve and the bounded cover.

/-!
# Sharp interval for the first 185 prime sums

Extend @billylubanski's translated sieve with @drdedge's prime enumeration.
Only the 189 primes through 1129 are needed as sieving divisors. The next
prime is 1151, whose square exceeds the whole interval. Their masks cover
the composite offsets. The surviving offsets, translated by the first
185 sums, cover every integer from 16867 to 1313590.

At 1313591 every one of those 185 translations fails. Index 187 works.
At 339905, already in the requested interval, all indices below 185 fail.
Thus the bound is sharp even there. On the new blocks k ≤ 185 < m is
automatic, so no exclusions on the offset are needed.
-/

namespace OMA.P_oeis_a007504_R1_H2_R1_H2_R1_H1

open OMA.S_oeis_a007504 (a)

/-
The trial division certificate, prime enumeration and prefix sums below adapt
@drdedge's proof in PR #376465 to the first 601 primes.
https://github.com/lefttosolve2/open-math-agents/blob/b8c6b65aba2aa72204085a6bb87c0125859b18a8/proofs/oeis-a007504.R1.H3.R1.H1.lean
-/
private def trialDiv : ℕ → ℕ → ℕ → Bool
  | 0, p, d => decide (d * d > p)
  | fuel + 1, p, d =>
    if d * d > p then true
    else if p % d == 0 then false
    else trialDiv fuel p (d + 1)

private def isPrimeB (p : ℕ) : Bool := decide (2 ≤ p) && trialDiv p p 2

private theorem trialDiv_sound (fuel p d : ℕ) (hd : 2 ≤ d)
    (h : trialDiv fuel p d = true) : ∀ k, d ≤ k → k * k ≤ p → ¬ k ∣ p := by
  induction fuel generalizing d with
  | zero =>
    simp only [trialDiv, decide_eq_true_eq] at h
    intro k hk hksq
    have : d * d ≤ k * k := Nat.mul_le_mul hk hk
    omega
  | succ fuel ih =>
    simp only [trialDiv] at h
    by_cases hsq : d * d > p
    · intro k hk hksq
      have : d * d ≤ k * k := Nat.mul_le_mul hk hk
      omega
    · simp only [hsq, ↓reduceIte] at h
      by_cases hmod : (p % d == 0) = true
      · simp [hmod] at h
      · simp only [hmod, Bool.false_eq_true, ↓reduceIte] at h
        intro k hk hksq hdiv
        by_cases hkd : k = d
        · subst hkd
          exact hmod (by simp [Nat.mod_eq_zero_of_dvd hdiv])
        · exact ih (d + 1) (by omega) h k (by omega) hksq hdiv

private theorem trialDiv_complete (fuel p d : ℕ) (hp : p.Prime) (hd : 2 ≤ d)
    (hfuel : p < d + fuel) : trialDiv fuel p d = true := by
  induction fuel generalizing d with
  | zero =>
    simp only [trialDiv, decide_eq_true_eq]
    have : d ≤ d * d := Nat.le_mul_self d
    omega
  | succ fuel ih =>
    simp only [trialDiv]
    by_cases hsq : d * d > p
    · simp [hsq]
    · simp only [hsq, ↓reduceIte]
      by_cases hmod : (p % d == 0) = true
      · simp only [beq_iff_eq] at hmod
        have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
        rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | heq
        · omega
        · subst heq
          have : 2 * d ≤ d * d := Nat.mul_le_mul_right d hp.two_le
          omega
      · simp only [hmod, Bool.false_eq_true, ↓reduceIte]
        exact ih (d + 1) (by omega) (by omega)

private theorem isPrimeB_sound (p : ℕ) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  have hno := trialDiv_sound p p 2 le_rfl h.2
  by_contra hnp
  have hmf_ge : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
  have hmf_sq : p.minFac * p.minFac ≤ p := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  exact hno p.minFac hmf_ge hmf_sq (Nat.minFac_dvd p)

private theorem isPrimeB_complete (p : ℕ) (hp : p.Prime) : isPrimeB p = true := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hp.two_le, trialDiv_complete p p 2 hp le_rfl (by omega)⟩

private def undelta : ℕ → List ℕ → List ℕ
  | _, [] => []
  | cur, d :: rest => let v := cur + d; v :: undelta v rest

private def primeDeltas : List ℕ :=
  [2, 1, 2, 2, 4, 2, 4, 2, 4, 6, 2, 6, 4, 2, 4, 6, 6, 2, 6, 4, 2, 6, 4, 6, 8, 4, 2, 4, 2, 4,
   14, 4, 6, 2, 10, 2, 6, 6, 4, 6, 6, 2, 10, 2, 4, 2, 12, 12, 4, 2, 4, 6, 2, 10, 6, 6, 6, 2, 6, 4,
   2, 10, 14, 4, 2, 4, 14, 6, 10, 2, 4, 6, 8, 6, 6, 4, 6, 8, 4, 8, 10, 2, 10, 2, 6, 4, 6, 8, 4, 2,
   4, 12, 8, 4, 8, 4, 6, 12, 2, 18, 6, 10, 6, 6, 2, 6, 10, 6, 6, 2, 6, 6, 4, 2, 12, 10, 2, 4, 6, 6,
   2, 12, 4, 6, 8, 10, 8, 10, 8, 6, 6, 4, 8, 6, 4, 8, 4, 14, 10, 12, 2, 10, 2, 4, 2, 10, 14, 4, 2, 4,
   14, 4, 2, 4, 20, 4, 8, 10, 8, 4, 6, 6, 14, 4, 6, 6, 8, 6, 12, 4, 6, 2, 10, 2, 6, 10, 2, 10, 2, 6,
   18, 4, 2, 4, 6, 6, 8, 6, 6, 22, 2, 10, 8, 10, 6, 6, 8, 12, 4, 6, 6, 2, 6, 12, 10, 18, 2, 4, 6, 2,
   6, 4, 2, 4, 12, 2, 6, 34, 6, 6, 8, 18, 10, 14, 4, 2, 4, 6, 8, 4, 2, 6, 12, 10, 2, 4, 2, 4, 6, 12,
   12, 8, 12, 6, 4, 6, 8, 4, 8, 4, 14, 4, 6, 2, 4, 6, 2, 6, 10, 20, 6, 4, 2, 24, 4, 2, 10, 12, 2, 10,
   8, 6, 6, 6, 18, 6, 4, 2, 12, 10, 12, 8, 16, 14, 6, 4, 2, 4, 2, 10, 12, 6, 6, 18, 2, 16, 2, 22, 6, 8,
   6, 4, 2, 4, 8, 6, 10, 2, 10, 14, 10, 6, 12, 2, 4, 2, 10, 12, 2, 16, 2, 6, 4, 2, 10, 8, 18, 24, 4, 6,
   8, 16, 2, 4, 8, 16, 2, 4, 8, 6, 6, 4, 12, 2, 22, 6, 2, 6, 4, 6, 14, 6, 4, 2, 6, 4, 6, 12, 6, 6,
   14, 4, 6, 12, 8, 6, 4, 26, 18, 10, 8, 4, 6, 2, 6, 22, 12, 2, 16, 8, 4, 12, 14, 10, 2, 4, 8, 6, 6, 4,
   2, 4, 6, 8, 4, 2, 6, 10, 2, 10, 8, 4, 14, 10, 12, 2, 6, 4, 2, 16, 14, 4, 6, 8, 6, 4, 18, 8, 10, 6,
   6, 8, 10, 12, 14, 4, 6, 6, 2, 28, 2, 10, 8, 4, 14, 4, 8, 12, 6, 12, 4, 6, 20, 10, 2, 16, 26, 4, 2, 12,
   6, 4, 12, 6, 8, 4, 8, 22, 2, 4, 2, 12, 28, 2, 6, 6, 6, 4, 6, 2, 12, 4, 12, 2, 10, 2, 16, 2, 16, 6,
   20, 16, 8, 4, 2, 4, 2, 22, 8, 12, 6, 10, 2, 4, 6, 2, 6, 10, 2, 12, 10, 2, 10, 14, 6, 4, 6, 8, 6, 6,
   16, 12, 2, 4, 14, 6, 4, 8, 10, 8, 6, 6, 22, 6, 2, 10, 14, 4, 6, 18, 2, 10, 14, 4, 2, 10, 14, 4, 8, 18,
   4, 6, 2, 4, 6, 2, 12, 4, 20, 22, 12, 2, 4, 6, 6, 2, 6, 22, 2, 6, 16, 6, 12, 2, 6, 12, 16, 2, 4, 6,
   14, 4, 2, 18, 24, 10, 6, 2, 10, 2, 10, 2, 10, 6, 2, 10, 2, 10, 6, 8, 30, 10, 2, 10, 8, 6, 10, 18, 6, 12,
   12]

private def primeList : List ℕ := undelta 0 primeDeltas

private def prefixSums : ℕ → List ℕ → List ℕ
  | cur, [] => [cur]
  | cur, p :: rest => cur :: prefixSums (cur + p) rest

def aList : List ℕ := prefixSums 0 primeList

private def allCompositeB : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi => decide (hi ≤ lo)
  | fuel + 1, lo, hi => if hi ≤ lo then true else !isPrimeB lo && allCompositeB fuel (lo + 1) hi

private theorem allCompositeB_sound (fuel lo hi : ℕ) (h : allCompositeB fuel lo hi = true) :
    ∀ x, lo ≤ x → x < hi → ¬ x.Prime := by
  induction fuel generalizing lo with
  | zero =>
    simp only [allCompositeB, decide_eq_true_eq] at h
    intro x hx1 hx2; omega
  | succ fuel ih =>
    simp only [allCompositeB] at h
    by_cases hle : hi ≤ lo
    · intro x hx1 hx2; omega
    · simp only [hle, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h
      intro x hx1 hx2
      by_cases hxeq : x = lo
      · subst hxeq
        intro hp
        rw [isPrimeB_complete x hp] at h
        exact Bool.false_ne_true h.1.symm
      · exact ih (lo + 1) h.2 x (by omega) hx2

private def checkPrimeSeq : ℕ → List ℕ → Bool
  | _, [] => true
  | prev, p :: rest => decide (prev < p) && isPrimeB p && allCompositeB (p - prev) (prev + 1) p && checkPrimeSeq p rest

private theorem checkPrimeSeq_sound (prev : ℕ) (ps : List ℕ) (i0 : ℕ)
    (hprev : (prev = 0 ∧ i0 = 0) ∨ (i0 > 0 ∧ Nat.nth Nat.Prime (i0 - 1) = prev))
    (hc : checkPrimeSeq prev ps = true) :
    ∀ j, j < ps.length → Nat.nth Nat.Prime (i0 + j) = ps.getD j 0 := by
  induction ps generalizing prev i0 with
  | nil => intro j hj; simp at hj
  | cons p rest ih =>
    simp only [checkPrimeSeq, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hlt, hpB⟩, hcomp⟩, hrest⟩ := hc
    have hp : p.Prime := isPrimeB_sound p hpB
    have hno : ∀ x, prev < x → x < p → ¬ x.Prime := fun x hx1 hx2 =>
      allCompositeB_sound (p - prev) (prev + 1) p hcomp x (by omega) hx2
    have hnth : Nat.nth Nat.Prime i0 = p := by
      rcases hprev with ⟨rfl, rfl⟩ | ⟨hi0, hlast⟩
      · have h2 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
        rw [h2]
        by_contra hne
        have hle : 2 ≤ p := hp.two_le
        exact hno 2 (by omega) (lt_of_le_of_ne hle hne) Nat.prime_two
      · have hgt : prev < Nat.nth Nat.Prime i0 := by
          rw [← hlast]
          exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
        have hle : Nat.nth Nat.Prime i0 ≤ p := by
          by_contra hgtp
          have hlt2 : Nat.count Nat.Prime p < i0 := by
            by_contra hge
            have h1 : i0 ≤ Nat.count Nat.Prime p := not_lt.mp hge
            have h2 := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone h1
            rw [Nat.nth_count hp] at h2
            exact absurd h2 (not_le.mpr (lt_of_not_ge hgtp))
          have h3 : p ≤ prev := by
            rw [← hlast, ← Nat.nth_count hp]
            exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
          omega
        by_contra hne
        exact hno (Nat.nth Nat.Prime i0) hgt (lt_of_le_of_ne hle hne) (Nat.prime_nth_prime i0)
    intro j hj
    cases j with
    | zero => simpa using hnth
    | succ j =>
      have hres := ih p (i0 + 1) (Or.inr ⟨by omega, by simpa using hnth⟩) hrest j (by simpa using hj)
      simpa [add_assoc, add_comm 1 j] using hres

private theorem undelta_len (cur : ℕ) (ds : List ℕ) : (undelta cur ds).length = ds.length := by
  induction ds generalizing cur with
  | nil => rfl
  | cons d rest ih => simp [undelta, ih]

private theorem prefixSums_len (cur : ℕ) (ps : List ℕ) : (prefixSums cur ps).length = ps.length + 1 := by
  induction ps generalizing cur with
  | nil => rfl
  | cons p rest ih => simp [prefixSums, ih]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem primeDeltas_len : primeDeltas.length = 601 := by decide +kernel

private theorem primeList_len : primeList.length = 601 := by
  rw [primeList, undelta_len, primeDeltas_len]

theorem aList_len : aList.length = 602 := by
  rw [aList, prefixSums_len, primeList_len]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem primeList_valid : checkPrimeSeq 0 primeList = true := by
  decide +kernel

private theorem nth_prime_eq (i : ℕ) (hi : i < 601) :
    Nat.nth Nat.Prime i = primeList.getD i 0 := by
  have h := checkPrimeSeq_sound 0 primeList 0 (Or.inl ⟨rfl, rfl⟩) primeList_valid i
  rw [primeList_len] at h
  simpa using h hi

theorem sum_succ (m : ℕ) : a (m + 1) = a m + Nat.nth Nat.Prime m := by
  have h : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hn : m + 1 ∉ Finset.Icc 1 m := by simp
  unfold a
  rw [← Finset.Ico_insert_right (show 1 ≤ m + 1 by omega), h, Finset.sum_insert hn]
  simp [add_comm]

private theorem prefixSums_getD (cur : ℕ) (ps : List ℕ) (k : ℕ) (hk : k < ps.length) :
    (prefixSums cur ps).getD (k + 1) 0 = (prefixSums cur ps).getD k 0 + ps.getD k 0 := by
  induction ps generalizing cur k with
  | nil => simp at hk
  | cons p rest ih =>
    cases k with
    | zero =>
      cases rest <;> simp [prefixSums]
    | succ k =>
      have hres := ih (cur + p) k (by simpa using hk)
      simpa [prefixSums] using hres

private theorem prefixSums_getD_zero (cur : ℕ) (ps : List ℕ) :
    (prefixSums cur ps).getD 0 0 = cur := by
  cases ps <;> simp [prefixSums]

theorem a_eq_aList (i : ℕ) (hi : i ≤ 601) : a i = aList[i]?.getD 0 := by
  change a i = aList.getD i 0
  induction i with
  | zero =>
    rw [aList, prefixSums_getD_zero]
    simp [a]
  | succ k ih =>
    rw [sum_succ, ih (by omega), nth_prime_eq k (by omega)]
    exact (prefixSums_getD 0 primeList k (by rw [primeList_len]; omega)).symm

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
theorem a601 : a 601 = 1227516 := by
  rw [a_eq_aList 601 le_rfl]
  decide +kernel

end OMA.P_oeis_a007504_R1_H2_R1_H2_R1_H1



namespace OMA.P_oeis_a007504_R1_H2_R1_H2_R1_H1

private def sieveRun (d : ℕ) : ℕ → ℕ
  | 0 => 1 <<< (d * 2)
  | t + 1 =>
    let b := sieveRun d t
    let s := d <<< t
    if s < 1313591 then b ||| (b <<< s) else b

private def sieveBad : ℕ → ℕ
  | 0 => 3
  | n + 1 => sieveBad n ||| sieveRun (primeList.getD n 0) 20

private def primeMask : ℕ :=
  let a := (1 <<< 1313591) - 1
  a ^^^ (a &&& sieveBad 189)

private theorem sieveRun_hit (d t k : ℕ) (hk : k < 2 ^ t)
    (hb : d * (k + 2) < 1313591) :
    (sieveRun d t).testBit (d * (k + 2)) = true := by
  induction t generalizing k with
  | zero =>
    have : k = 0 := by simpa using hk
    subst k
    simp [sieveRun]
  | succ t ih =>
    rw [sieveRun]
    by_cases h : k < 2 ^ t
    · split
      · rw [Nat.testBit_or, ih k h hb, Bool.true_or]
      · exact ih k h hb
    · rw [pow_succ] at hk
      have he : d * (k + 2) = d * (k - 2 ^ t + 2) + (d <<< t) := by
        rw [Nat.shiftLeft_eq, ← Nat.mul_add]
        congr 1
        omega
      rw [he] at hb
      have hs : d <<< t < 1313591 := lt_of_le_of_lt (Nat.le_add_left _ _) hb
      have hu := ih (k - 2 ^ t) (by omega) (lt_of_le_of_lt (Nat.le_add_right _ _) hb)
      rw [if_pos hs, Nat.testBit_or, Nat.testBit_shiftLeft, he,
        Nat.add_sub_cancel, hu]
      simp

private theorem sieveBad_hit (n i k : ℕ) (hi : i < n) (hk : k < 2 ^ 20)
    (hb : primeList.getD i 0 * (k + 2) < 1313591) :
    (sieveBad n).testBit (primeList.getD i 0 * (k + 2)) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sieveBad, Nat.testBit_or, Bool.or_eq_true]
    by_cases lt : i < n
    · exact Or.inl (ih lt)
    have : i = n := by omega
    subst i
    exact Or.inr (sieveRun_hit _ _ _ hk hb)

private theorem sieveBad_small (n p : ℕ) (hp : p < 2) : (sieveBad n).testBit p = true := by
  induction n with
  | zero => interval_cases p <;> decide
  | succ n ih => rw [sieveBad, Nat.testBit_or, ih, Bool.true_or]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem sieveBad_of_not_prime (p : ℕ) (hp : p < 1313591) (hn : ¬Nat.Prime p) :
    (sieveBad 189).testBit p = true := by
  by_cases h : p < 2
  · exact sieveBad_small _ p h
  have hprime := Nat.minFac_prime (show p ≠ 1 by omega)
  have hd := hprime.two_le
  have he := Nat.minFac_sq_le_self (show 0 < p by omega) hn
  have bound : p.minFac < 1151 := by
    by_contra! ht
    have := Nat.pow_le_pow_left ht 2
    omega
  have stop : Nat.nth Nat.Prime 189 = 1151 := by
    rw [nth_prime_eq _ (by decide)]
    decide +kernel
  let i := Nat.count Nat.Prime p.minFac
  have eq : Nat.nth Nat.Prime i = p.minFac := Nat.nth_count hprime
  have hi : i < 189 := by
    apply (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp
    rwa [eq,stop]
  have hi' : primeList.getD i 0 = p.minFac := (nth_prime_eq i (by omega)).symm.trans eq
  have hq := Nat.minFac_le_div (show 0 < p by omega) hn
  have hprod := Nat.mul_div_cancel' (Nat.minFac_dvd p)
  have hb : p / p.minFac - 2 < 2 ^ 20 := by
    have := Nat.mul_le_mul_right (p / p.minFac) hd
    omega
  have prod : primeList.getD i 0 * (p / p.minFac - 2 + 2) = p := by
    rw [hi', Nat.sub_add_cancel (by omega), hprod]
  have hit := sieveBad_hit _ _ _ hi hb (by rwa [prod])
  rwa [prod] at hit

private theorem sieveCompl_sound (a b p : ℕ)
    (h : (a ^^^ (a &&& b)).testBit p = true) (he : b.testBit p = true) : False := by
  rw [Nat.testBit_xor, Nat.testBit_and, he] at h
  cases a.testBit p <;> simp_all

private theorem primeMask_sound (p : ℕ) (hp : p < 1313591)
    (h : primeMask.testBit p = true) : Nat.Prime p := by
  by_contra hn
  exact sieveCompl_sound ((1 <<< 1313591) - 1) (sieveBad 189) p h
    (sieveBad_of_not_prime p hp hn)

end OMA.P_oeis_a007504_R1_H2_R1_H2_R1_H1
namespace OMA.P_oeis_a007504_R1_H2_R1_H2_R1_H1

open OMA.S_oeis_a007504 (a)

-- A shift by s represents sums s+p. Discard bits 0 through 2 before shifting.
private def oneShift (k s : ℕ) : ℕ :=
  if 0 < k ∧ (s + 1) % 2 = k % 2 then (primeMask >>> 3) <<< (s + 3) else 0

private def layers : ℕ → List ℕ → ℕ
  | _, [] => 0
  | k, s :: xs => oneShift k s ||| layers (k+1) xs

private theorem oneShift_sound (n k s : ℕ) (h : (oneShift k s).testBit n = true) :
    0 < k ∧ (s+1) % 2 = k % 2 ∧ s+3 ≤ n ∧ primeMask.testBit (n-s) = true := by
  unfold oneShift at h
  split at h
  · rename_i hks
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_shiftRight] at h
    obtain ⟨hle,hp⟩ := h
    rw [show 3 + (n - (s+3)) = n-s by omega] at hp
    exact ⟨hks.1,hks.2,hle,hp⟩
  · simp at h

private theorem layers_sound (n k : ℕ) (xs : List ℕ) (h : (layers k xs).testBit n = true) :
    ∃ i < xs.length, (oneShift (k+i) (xs[i]?.getD 0)).testBit n = true := by
  induction xs generalizing k with
  | nil => simp [layers] at h
  | cons s xs ih =>
    rw [layers, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hh | ht
    · exact ⟨0, by simp, by simpa using hh⟩
    · obtain ⟨i,hi,hx⟩ := ih (k+1) ht
      refine ⟨i+1, by simpa using hi, ?_⟩
      rw [show k + (i+1) = k+1+i by omega, List.getElem?_cons_succ]
      exact hx

private def lowBits (t : ℕ) : ℕ := (1 <<< t) - 1

private theorem lowBits_bit (t n : ℕ) : (lowBits t).testBit n = decide (n < t) := by
  rw [lowBits, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]

private def covered : ℕ := layers 0 (aList.take 186)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem coverage : ((covered ||| lowBits 16867) &&& lowBits 1313591) = lowBits 1313591 := by
  decide +kernel

/-- Every number in this interval has a prime-sum witness among the first 185 indices. -/
theorem bounded_prime_sums (n : ℕ) (hn : 16866 < n) (hu : n < 1313591) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 185 ∧ (n+k)%2 = 0 ∧ a k + 3 ≤ n ∧ (n-a k).Prime := by
  have hcov := congrArg (fun b : ℕ => b.testBit n) coverage
  have hl : ¬ n < 16867 := by omega
  simp only [Nat.testBit_and, Nat.testBit_or, lowBits_bit, decide_eq_true hu,
    decide_eq_false hl, Bool.or_false, Bool.and_true] at hcov
  obtain ⟨k,hk,hit⟩ := layers_sound n 0 (aList.take 186) hcov
  have hk' : k < 186 := by simpa [aList_len] using hk
  rw [Nat.zero_add, List.getElem?_take_of_lt hk', ← a_eq_aList k (by omega)] at hit
  obtain ⟨hk0,hpar,hle,hp⟩ := oneShift_sound n k (a k) hit
  have hpr := primeMask_sound (n-a k) (by omega) hp
  have hodd := hpr.eq_two_or_odd.resolve_left (by omega)
  exact ⟨k,hk0,by omega,by omega,hle,hpr⟩

private theorem a_strict : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [sum_succ]
  exact Nat.lt_add_of_pos_right (Nat.prime_nth_prime k).pos

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
/-- In the later interval the same fixed family works even for prime offsets. -/
theorem uniform (m r : ℕ) (lo : 300 < m) (hi : m ≤ 600) (hr : r < Nat.nth Nat.Prime m) :
    ∃ k ∈ Set.Ico 1 186, (a m + r + k) % 2 = 0 ∧ (a m + r - a k).Prime := by
  have left : a 301 = 273054 := by
    rw [a_eq_aList 301 (by decide)]
    decide +kernel
  have hlow : a 301 ≤ a m := a_strict.monotone (by omega)
  have hnext : a m + r < a (m+1) := by rw [sum_succ]; omega
  have hcap : a (m+1) ≤ a 601 := a_strict.monotone (by omega)
  rw [a601] at hcap
  obtain ⟨k,hk,hb,hpar,_,hp⟩ := bounded_prime_sums (a m+r) (by omega) (by omega)
  exact ⟨k,⟨hk,by omega⟩,hpar,hp⟩

-- Sharpness uses the trial test's completeness, independently of the sieve.
private def misses (n b : ℕ) : Bool :=
  (List.range' 1 b).all fun i => !(isPrimeB (n - aList[i]?.getD 0))

private theorem misses_sound (n b : ℕ) (hb : b ≤ 601) (h : misses n b = true) :
    ∀ k : ℕ, 1 ≤ k → k ≤ b → ¬ (n - a k).Prime := by
  intro k hk hkb hp
  have him : k ∈ List.range' 1 b := List.mem_range'.mpr ⟨k-1, by omega, by omega⟩
  have hx := List.all_eq_true.mp h k him
  rw [← a_eq_aList k (by omega), isPrimeB_complete _ hp] at hx
  contradiction

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
/-- The first integer beyond the cover misses every earlier index, even 186. -/
theorem first_miss :
    (∀ k : ℕ, 1 ≤ k → k ≤ 186 → ¬ (1313591 - a k).Prime) ∧
    (1313591 - a 187).Prime := by
  refine ⟨misses_sound _ _ (by decide) (by decide +kernel), ?_⟩
  rw [a_eq_aList 187 (by decide)]
  exact isPrimeB_sound _ (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
/-- At m = 332 the original hypotheses hold for r = 1626. No k < 185 works. -/
theorem sharp_in_block :
    1626 < Nat.nth Nat.Prime 332 ∧ 16866 < a 332 + 1626 ∧ ¬ Nat.Prime 1626 ∧
    a 332 + 1626 - 2 ∉ a '' Set.Ico 1 332 ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 184 → ¬ (a 332 + 1626 - a k).Prime) ∧
    (a 332 + 1626 - a 185).Prime := by
  have val : a 332 = 338279 := by
    rw [a_eq_aList _ (by decide)]
    decide +kernel
  refine ⟨?_, by omega, ?_, ?_, ?_, ?_⟩
  · rw [nth_prime_eq _ (by decide)]
    decide +kernel
  · intro hp
    have := isPrimeB_complete _ hp
    exact absurd this (by decide +kernel)
  · rintro ⟨i, hi, he⟩
    have := a_strict (show i < 332 from hi.2)
    omega
  · rw [val]
    exact misses_sound _ _ (by decide) (by decide +kernel)
  · rw [val, a_eq_aList 185 (by decide)]
    exact isPrimeB_sound _ (by decide +kernel)

end OMA.P_oeis_a007504_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a007504_R1_H2_R1_H2_R1.H1 := by
  intro m r lo hi _ _ hr _ _ _
  obtain ⟨k, hk, hpar, hp⟩ := OMA.P_oeis_a007504_R1_H2_R1_H2_R1_H1.uniform m r lo hi hr
  exact ⟨k, ⟨hk.1, lt_trans hk.2 (by omega)⟩, hpar, hp⟩
