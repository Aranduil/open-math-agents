import OMAReductions.R_wp_agrawal_s_conjecture_R1_H3_R1_H1_R1_H2_R1
import Mathlib

-- Source: reductions/wp-agrawal-s-conjecture.R1.H3.R1.H1.R1.H2.R1.lean
-- Source: proofs/wp-agrawal-s-conjecture.R1.H3.R1.H1.R1.H1.lean (commit e7db7ec1226dd53090e3b410d392b3333c903d2d)
-- Credit: @huurou
-- Credit: @para1lel (PR #376655, bucket-sum and Pascal-row elimination framework for n ≤ 300)

/-
# Elimination of `wp-agrawal-s-conjecture.R1.H3.R1.H1.R1.H2.R1.H1` (`300 < n ≤ 600`)

From `((X^p - 1)^n.minFac) ∣ (X - 1)^n - (X^n - 1)` in `(ZMod n)[X]`, we have
`(X^p - 1) ∣ (X - 1)^n - (X^n - 1)`. Reducing modulo the odd prime `q = n.minFac` and applying
Frobenius `(X - 1)^q = X^q - 1` in `(ZMod q)[X]` gives
`(X^p - 1) ∣ (X^q - 1)^m - (X^(q * m) - 1)` where `m = n / q`. Hence every mod-`p` coefficient
bucket sum of `(X^q - 1)^m - (X^(q * m) - 1)` vanishes in `ZMod q`. A Pascal-row computation
modulo `q` in `decide +kernel` checks all odd composite `300 < n ≤ 600` and primes `5 ≤ p`
satisfying `(p + 2) * n.minFac ≤ n`, `Nat.Coprime n p`, `p^(n - 1) ≡ 1 [MOD n]`,
`∀ q, q.Prime → q^2 ∣ n → p^(q - 1) ≡ 1 [MOD q^2]`, and `¬ p ∣ n^2 - 1` (81 surviving pairs
across 28 values of `n`), verifying a nonzero bucket `a < 10` modulo `q` in every case.
-/

namespace AgrawalR1H3R1H1R1H2R1H1

open Polynomial Finset

private def bucketSum {R : Type*} [CommRing R] (N r a : ℕ) (f : Polynomial R) : R :=
  ∑ k ∈ Finset.range N, if k % r = a then f.coeff k else 0

private lemma bucketSum_zero {R : Type*} [CommRing R] (N r a : ℕ) :
    bucketSum N r a (0 : Polynomial R) = 0 := by
  simp [bucketSum]

private lemma bucketSum_add {R : Type*} [CommRing R] (N r a : ℕ) (f g : Polynomial R) :
    bucketSum N r a (f + g) = bucketSum N r a f + bucketSum N r a g := by
  simp only [bucketSum, Polynomial.coeff_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

private lemma bucketSum_sub {R : Type*} [CommRing R] (N r a : ℕ) (f g : Polynomial R) :
    bucketSum N r a (f - g) = bucketSum N r a f - bucketSum N r a g := by
  simp only [bucketSum, Polynomial.coeff_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

private lemma bucketSum_sum {R : Type*} [CommRing R] (N r a : ℕ) (s : Finset ℕ)
    (F : ℕ → Polynomial R) :
    bucketSum N r a (∑ m ∈ s, F m) = ∑ m ∈ s, bucketSum N r a (F m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bucketSum_zero]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, bucketSum_add, ih, Finset.sum_insert hx]

private lemma coeff_C_mul_X_pow_eq {R : Type*} [CommRing R] (c : R) (t k : ℕ) :
    (Polynomial.C c * Polynomial.X ^ t).coeff k = if k = t then c else 0 := by
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs <;> simp

private lemma bucketSum_C_mul_X_pow {R : Type*} [CommRing R] {N r a t : ℕ} (c : R) (ht : t < N) :
    bucketSum N r a (Polynomial.C c * Polynomial.X ^ t) = if t % r = a then c else 0 := by
  simp only [bucketSum, coeff_C_mul_X_pow_eq]
  have h1 : (∑ k ∈ Finset.range N, if k % r = a then (if k = t then c else 0) else 0) =
      ∑ k ∈ Finset.range N, if k = t then (if t % r = a then c else 0) else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hkt : k = t
    · subst hkt; simp
    · simp [hkt]
  rw [h1]
  simp [Finset.mem_range.mpr ht]

private lemma bucketSum_mul_X_pow_sub_one {R : Type*} [CommRing R] {N r a : ℕ}
    (g : Polynomial R) (hN : g.natDegree + r < N) :
    bucketSum N r a ((Polynomial.X ^ r - 1) * g) = 0 := by
  conv_lhs => rw [Polynomial.as_sum_range g]
  rw [Finset.mul_sum, bucketSum_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hm_lt : m < g.natDegree + 1 := Finset.mem_range.mp hm
  have hmr : m + r < N := by omega
  have hmN : m < N := by omega
  have hmul : (Polynomial.X ^ r - 1) * (Polynomial.C (g.coeff m) * Polynomial.X ^ m) =
      Polynomial.C (g.coeff m) * Polynomial.X ^ (m + r) -
        Polynomial.C (g.coeff m) * Polynomial.X ^ m := by
    rw [pow_add]; ring
  rw [← Polynomial.C_mul_X_pow_eq_monomial, hmul, bucketSum_sub, bucketSum_C_mul_X_pow _ hmr,
    bucketSum_C_mul_X_pow _ hmN, Nat.add_mod_right, sub_self]

private lemma sub_one_pow_prime {q : ℕ} (hq : q.Prime) (hq_odd : Odd q) :
    (Polynomial.X - 1 : Polynomial (ZMod q)) ^ q = Polynomial.X ^ q - 1 := by
  have hsub : (Polynomial.X - 1 : Polynomial (ZMod q)) = Polynomial.X + Polynomial.C (-1 : ZMod q) := by
    simp [sub_eq_add_neg]
  rw [hsub, add_pow, Finset.sum_range_succ]
  have hq0 : 0 < q := hq.pos
  have hrange : Finset.range q = Finset.range ((q - 1) + 1) := congrArg Finset.range (by omega)
  rw [hrange, Finset.sum_range_succ']
  have hmid : ∑ x ∈ Finset.range (q - 1),
      Polynomial.X ^ (x + 1) * Polynomial.C (-1 : ZMod q) ^ (q - (x + 1)) *
        (q.choose (x + 1) : Polynomial (ZMod q)) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hlt : x + 1 < q := by
      have hx' := Finset.mem_range.mp hx
      omega
    have hdvd : q ∣ q.choose (x + 1) := hq.dvd_choose_self (by omega) hlt
    have hzero : (q.choose (x + 1) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have hzeroP : (q.choose (x + 1) : Polynomial (ZMod q)) = 0 := by
      rw [← Polynomial.C_eq_natCast, hzero, map_zero]
    rw [hzeroP, mul_zero]
  rw [hmid, zero_add]
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul,
    Nat.sub_self, Nat.choose_self]
  rw [← map_pow, hq_odd.neg_one_pow, map_neg, map_one]
  ring

private lemma bucketSum_frob_odd {R : Type*} [CommRing R] {N q m r a : ℕ}
    (hm_odd : Odd m) (hqmN : q * m < N) :
    bucketSum N r a ((Polynomial.X ^ q - 1 : Polynomial R) ^ m - (Polynomial.X ^ (q * m) - 1)) =
      ∑ j ∈ Finset.range m, if 1 ≤ j ∧ (q * j) % r = a then
        (-1 : R) ^ (m - j) * (Nat.choose m j : R) else 0 := by
  have hm1 : 1 ≤ m := by rcases hm_odd with ⟨t, rfl⟩; omega
  have h0N : 0 < N := by omega
  have hsub : (Polynomial.X ^ q - 1 : Polynomial R) = Polynomial.X ^ q + Polynomial.C (-1 : R) := by
    simp [sub_eq_add_neg]
  rw [bucketSum_sub, bucketSum_sub, hsub, add_pow, bucketSum_sum]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      bucketSum N r a ((Polynomial.X ^ q) ^ j * Polynomial.C (-1 : R) ^ (m - j) *
          (m.choose j : Polynomial R)) =
        if (q * j) % r = a then (-1 : R) ^ (m - j) * (Nat.choose m j : R) else 0 := by
    intro j hj
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hqjN : q * j < N := lt_of_le_of_lt (Nat.mul_le_mul_left q hj_le) hqmN
    have heq : (Polynomial.X ^ q : Polynomial R) ^ j * Polynomial.C (-1 : R) ^ (m - j) *
        (m.choose j : Polynomial R) =
        Polynomial.C ((-1 : R) ^ (m - j) * (Nat.choose m j : R)) * Polynomial.X ^ (q * j) := by
      rw [← pow_mul, ← map_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul]
      ring
    rw [heq, bucketSum_C_mul_X_pow _ hqjN]
  rw [Finset.sum_congr rfl hterm]
  have hXqm : bucketSum N r a (Polynomial.X ^ (q * m) : Polynomial R) =
      if (q * m) % r = a then 1 else 0 := by
    simpa using bucketSum_C_mul_X_pow (N := N) (r := r) (a := a) (1 : R) hqmN
  have h1 : bucketSum N r a (1 : Polynomial R) = if 0 = a then 1 else 0 := by
    have h := bucketSum_C_mul_X_pow (N := N) (r := r) (a := a) (t := 0) (1 : R) h0N
    simp only [map_one, pow_zero, mul_one] at h
    rw [h]
    by_cases h0 : a = 0
    · subst h0; simp
    · have hne : 0 ≠ a := Ne.symm h0
      rw [if_neg (by simpa using hne), if_neg hne]
  rw [hXqm, h1, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
  have hrange : Finset.range m = Finset.range ((m - 1) + 1) := congrArg Finset.range (by omega)
  rw [hrange, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [mul_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    hm_odd.neg_one_pow, Nat.zero_mod]
  have h10 : ¬ (1 ≤ 0) := by omega
  simp only [h10, false_and, ↓reduceIte, add_zero]
  have hrest : ∑ x ∈ Finset.range (m - 1),
      (if (q * (x + 1)) % r = a then (-1 : R) ^ (m - (x + 1)) * (m.choose (x + 1) : R) else 0) =
      ∑ x ∈ Finset.range (m - 1),
      (if 1 ≤ x + 1 ∧ (q * (x + 1)) % r = a then
        (-1 : R) ^ (m - (x + 1)) * (m.choose (x + 1) : R) else 0) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx1 : 1 ≤ x + 1 := Nat.succ_le_succ (Nat.zero_le x)
    simp [hx1]
  rw [hrest]
  set S := ∑ x ∈ Finset.range (m - 1),
    if 1 ≤ x + 1 ∧ (q * (x + 1)) % r = a then
      (-1 : R) ^ (m - (x + 1)) * (m.choose (x + 1) : R) else 0
  by_cases h0 : 0 = a
  · by_cases hqm : (q * m) % r = a
    · simp only [if_pos h0, if_pos hqm]; ring
    · simp only [if_pos h0, if_neg hqm]; ring
  · by_cases hqm : (q * m) % r = a
    · simp only [if_neg h0, if_pos hqm]; ring
    · simp only [if_neg h0, if_neg hqm]; ring

private def nextRowAux (M : ℕ) : ℕ → List ℕ → List ℕ
  | prev, [] => [prev % M]
  | prev, x :: xs => ((prev + x) % M) :: nextRowAux M x xs

private def pascalRow (M : ℕ) : ℕ → List ℕ
  | 0 => [1 % M]
  | n + 1 => nextRowAux M 0 (pascalRow M n)

private lemma nextRowAux_len (M prev : ℕ) (L : List ℕ) :
    (nextRowAux M prev L).length = L.length + 1 := by
  induction L generalizing prev with
  | nil => rfl
  | cons x xs ih => simp [nextRowAux, ih]

private lemma pascalRow_len (M n : ℕ) : (pascalRow M n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pascalRow, nextRowAux_len, ih]

private lemma nextRowAux_getElem (M : ℕ) :
    ∀ (L : List ℕ) (prev k : ℕ) (hk : k < (nextRowAux M prev L).length),
      (nextRowAux M prev L)[k]'hk =
        ((match k with | 0 => prev | j + 1 => L.getD j 0) + L.getD k 0) % M := by
  intro L
  induction L with
  | nil =>
    intro prev k hk
    have hk0 : k = 0 := by simp [nextRowAux] at hk; omega
    subst hk0
    simp [nextRowAux]
  | cons x xs ih =>
    intro prev k hk
    cases k with
    | zero => simp [nextRowAux]
    | succ j =>
      simp only [nextRowAux, List.getElem_cons_succ]
      rw [ih x j]
      cases j with
      | zero => simp
      | succ m => simp

private lemma pascalRow_getElem (M n : ℕ) :
    ∀ k (hk : k < (pascalRow M n).length), (pascalRow M n)[k]'hk = Nat.choose n k % M := by
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by simp [pascalRow] at hk; omega
    subst hk0
    simp [pascalRow]
  | succ n ih =>
    intro k hk
    have hlen : (pascalRow M n).length = n + 1 := pascalRow_len M n
    have hk_le : k < n + 2 := by rw [pascalRow_len] at hk; exact hk
    have hk' : k < (nextRowAux M 0 (pascalRow M n)).length := hk
    change (nextRowAux M 0 (pascalRow M n))[k]'hk' = Nat.choose (n + 1) k % M
    rw [nextRowAux_getElem]
    cases k with
    | zero =>
      have h0 : 0 < (pascalRow M n).length := by omega
      rw [List.getD_eq_getElem _ _ h0, ih 0 h0]
      simp
    | succ k =>
      dsimp only
      have hkl : k < (pascalRow M n).length := by omega
      rw [List.getD_eq_getElem _ _ hkl, ih k hkl]
      by_cases hkr : k + 1 < (pascalRow M n).length
      · rw [List.getD_eq_getElem _ _ hkr, ih (k + 1) hkr, Nat.choose_succ_succ]
        exact (Nat.add_mod (Nat.choose n k) (Nat.choose n (k + 1)) M).symm
      · have hk_n : k = n := by omega
        rw [List.getD_eq_default _ _ (by omega)]
        subst hk_n
        simp

private def bucketListFrob (q m r a : ℕ) : ℕ → ℕ → List ℕ → ℕ
  | _, acc, [] => acc
  | j, acc, c :: rest =>
    let acc' :=
      if ((q * j) % r == a) && (j != 0) && Nat.blt j m then
        let term := if (m - j) % 2 == 0 then c else (q - c % q) % q
        (acc + term) % q
      else acc
    bucketListFrob q m r a (j + 1) acc' rest

private lemma neg_term_cast {M c : ℕ} (hM : 0 < M) :
    (((M - c % M) % M : ℕ) : ZMod M) = -(c : ZMod M) := by
  have hlt : c % M < M := Nat.mod_lt c hM
  rw [ZMod.natCast_mod]
  have hadd : ((M - c % M : ℕ) : ZMod M) + ((c % M : ℕ) : ZMod M) = 0 := by
    rw [← Nat.cast_add, Nat.sub_add_cancel (Nat.le_of_lt hlt), ZMod.natCast_self]
  rw [ZMod.natCast_mod] at hadd
  exact eq_neg_of_add_eq_zero_left hadd

private lemma cond_bool_iff (q m r a j : ℕ) :
    ((((q * j) % r == a) && (j != 0) && Nat.blt j m) = true) ↔
      (1 ≤ j ∧ j < m ∧ (q * j) % r = a) := by
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Nat.blt_eq]
  omega

private lemma bucketListFrob_cast {q m r a : ℕ} (hq : 0 < q) :
    ∀ (L : List ℕ) (j0 acc : ℕ),
      (∀ i (hi : i < L.length), L[i]'hi = Nat.choose m (j0 + i) % q) →
      ((bucketListFrob q m r a j0 acc L : ℕ) : ZMod q) =
        (acc : ZMod q) + ∑ i ∈ Finset.range L.length,
          if 1 ≤ j0 + i ∧ j0 + i < m ∧ (q * (j0 + i)) % r = a then
            (-1 : ZMod q) ^ (m - (j0 + i)) * (Nat.choose m (j0 + i) : ZMod q)
          else 0 := by
  intro L
  induction L with
  | nil =>
    intro j0 acc _
    simp [bucketListFrob]
  | cons c rest ih =>
    intro j0 acc hL
    have hc : c = Nat.choose m j0 % q := by
      have h0 := hL 0 (by simp)
      simpa only [List.getElem_cons_zero, add_zero] using h0
    have hrest : ∀ i (hi : i < rest.length), rest[i]'hi = Nat.choose m ((j0 + 1) + i) % q := by
      intro i hi
      have h := hL (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at h
      rwa [show j0 + (i + 1) = (j0 + 1) + i by omega] at h
    unfold bucketListFrob
    rw [ih (j0 + 1) _ hrest]
    simp only [List.length_cons, Finset.sum_range_succ']
    have hshift : ∀ i ∈ Finset.range rest.length,
        (if 1 ≤ j0 + 1 + i ∧ j0 + 1 + i < m ∧ (q * (j0 + 1 + i)) % r = a then
          (-1 : ZMod q) ^ (m - (j0 + 1 + i)) * (Nat.choose m (j0 + 1 + i) : ZMod q) else 0) =
        (if 1 ≤ j0 + (i + 1) ∧ j0 + (i + 1) < m ∧ (q * (j0 + (i + 1))) % r = a then
          (-1 : ZMod q) ^ (m - (j0 + (i + 1))) * (Nat.choose m (j0 + (i + 1)) : ZMod q) else 0) := by
      intro i _
      have heq : j0 + 1 + i = j0 + (i + 1) := by omega
      rw [heq]
    rw [Finset.sum_congr rfl hshift]
    by_cases hcond : 1 ≤ j0 ∧ j0 < m ∧ (q * j0) % r = a
    · have hcb : (((q * j0) % r == a) && (j0 != 0) && Nat.blt j0 m) = true :=
        (cond_bool_iff q m r a j0).mpr hcond
      simp only [hcb, ↓reduceIte, if_pos hcond, add_zero]
      rw [ZMod.natCast_mod, Nat.cast_add]
      have hterm : ((if ((m - j0) % 2 == 0) = true then c else (q - c % q) % q : ℕ) : ZMod q) =
          (-1 : ZMod q) ^ (m - j0) * (Nat.choose m j0 : ZMod q) := by
        by_cases hev : (m - j0) % 2 = 0
        · have hevb : ((m - j0) % 2 == 0) = true := beq_iff_eq.mpr hev
          have hEven : Even (m - j0) := Nat.even_iff.mpr hev
          rw [if_pos hevb, hEven.neg_one_pow, one_mul, hc, ZMod.natCast_mod]
        · have hevb : ((m - j0) % 2 == 0) ≠ true := by simp [hev]
          have hOdd : Odd (m - j0) := Nat.odd_iff.mpr (by omega)
          rw [if_neg hevb, hOdd.neg_one_pow, neg_one_mul, neg_term_cast hq, hc, ZMod.natCast_mod]
      rw [hterm]
      ring
    · have hcb : (((q * j0) % r == a) && (j0 != 0) && Nat.blt j0 m) ≠ true := by
        intro h; exact hcond ((cond_bool_iff q m r a j0).mp h)
      simp only [if_neg hcb, if_neg hcond, add_zero]

private lemma bucketListFrob_eq_bucketSum {q m r a : ℕ} (hq : 0 < q) (hm_odd : Odd m) {N : ℕ}
    (hqmN : q * m < N) :
    ((bucketListFrob q m r a 0 0 (pascalRow q m) : ℕ) : ZMod q) =
      bucketSum N r a
        ((Polynomial.X ^ q - 1 : Polynomial (ZMod q)) ^ m - (Polynomial.X ^ (q * m) - 1)) := by
  rw [bucketListFrob_cast hq (pascalRow q m) 0 0
    (fun i hi => by simpa using pascalRow_getElem q m i hi)]
  rw [bucketSum_frob_odd hm_odd hqmN, pascalRow_len q m]
  simp only [Nat.cast_zero, zero_add, Finset.sum_range_succ, lt_self_iff_false, false_and,
    and_false, ↓reduceIte, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j < m := Finset.mem_range.mp hj
  by_cases h1 : 1 ≤ j <;> by_cases h2 : (q * j) % r = a <;> simp [h1, h2, hjm]

private lemma bucketListFrob_lt (q m r a : ℕ) (hq : 0 < q) :
    ∀ (L : List ℕ) (j0 acc : ℕ), acc < q → bucketListFrob q m r a j0 acc L < q := by
  intro L
  induction L with
  | nil => intro j0 acc hacc; exact hacc
  | cons c rest ih =>
    intro j0 acc hacc
    unfold bucketListFrob
    apply ih
    by_cases hcond : (((q * j0) % r == a) && (j0 != 0) && Nat.blt j0 m) = true
    · rw [if_pos hcond]; exact Nat.mod_lt _ hq
    · rw [if_neg hcond]; exact hacc

private def anyBucketFrom (q m p : ℕ) (row : List ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | a, fuel + 1 => (bucketListFrob q m p a 0 0 row != 0) || anyBucketFrom q m p row (a + 1) fuel

private lemma anyBucketFrom_spec {q m p a fuel : ℕ} {row : List ℕ}
    (h : anyBucketFrom q m p row a fuel = true) :
    ∃ b : ℕ, bucketListFrob q m p b 0 0 row ≠ 0 := by
  induction fuel generalizing a with
  | zero => cases h
  | succ f ih =>
    simp only [anyBucketFrom, Bool.or_eq_true, bne_iff_ne] at h
    rcases h with h1 | h2
    · exact ⟨a, h1⟩
    · exact ih h2

private def noDivFrom (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDivFrom n (d + 1) f

private def isPrimeNat (n : ℕ) : Bool :=
  Nat.ble 2 n && noDivFrom n 2 n

private lemma noDivFrom_of_prime {n d f : ℕ} (hp : n.Prime) (hd : 2 ≤ d) :
    noDivFrom n d f = true := by
  induction f generalizing d with
  | zero => rfl
  | succ f ih =>
    unfold noDivFrom
    by_cases h1 : d * d > n
    · rw [if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : (n % d == 0) = true
      · exfalso
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
        rcases hp.eq_one_or_self_of_dvd d hdvd with h | h
        · omega
        · subst h; nlinarith [hp.two_le]
      · rw [if_neg h2]; exact ih (by omega)

private lemma isPrimeNat_of_prime {n : ℕ} (hp : n.Prime) : isPrimeNat n = true := by
  unfold isPrimeNat
  rw [Bool.and_eq_true, Nat.ble_eq]
  exact ⟨hp.two_le, noDivFrom_of_prime hp (by omega)⟩

private lemma noDivFrom_sound {n d f : ℕ} (h : noDivFrom n d f = true)
    (hf : d + f > n) : ∀ k, d ≤ k → k * k ≤ n → ¬ (k ∣ n) := by
  induction f generalizing d with
  | zero =>
    intro k hdk hkk
    nlinarith
  | succ f ih =>
    unfold noDivFrom at h
    by_cases h1 : d * d > n
    · intro k hdk hkk
      nlinarith
    · rw [if_neg h1] at h
      by_cases h2 : (n % d == 0) = true
      · rw [if_pos h2] at h; cases h
      · rw [if_neg h2] at h
        intro k hdk hkk hdvd
        rcases Nat.eq_or_lt_of_le hdk with rfl | hlt
        · exact h2 (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd))
        · exact ih h (by omega) k (by omega) hkk hdvd

private lemma prime_of_isPrimeNat {n : ℕ} (h : isPrimeNat n = true) : n.Prime := by
  unfold isPrimeNat at h
  rw [Bool.and_eq_true, Nat.ble_eq] at h
  rw [Nat.prime_def_lt']
  refine ⟨h.1, fun m hm2 hmn hdvd => ?_⟩
  by_cases hsq : m * m ≤ n
  · exact noDivFrom_sound h.2 (by omega) m hm2 hsq hdvd
  · obtain ⟨k, hk⟩ := hdvd
    have hk2 : 2 ≤ k := by nlinarith
    have hksq : k * k ≤ n := by nlinarith
    exact noDivFrom_sound h.2 (by omega) k hk2 hksq ⟨m, by linarith⟩

private def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | f + 1, base, exp, acc =>
    if exp == 0 then acc % m
    else
      let acc' := if exp % 2 == 1 then (acc * base) % m else acc
      powModAux m f ((base * base) % m) (exp / 2) acc'

private lemma powModAux_eq (m : ℕ) :
    ∀ f base exp acc, exp < 2 ^ f →
      powModAux m f base exp acc = (acc * base ^ exp) % m := by
  intro f
  induction f with
  | zero =>
    intro base exp acc hexp
    have he0 : exp = 0 := by simp at hexp; omega
    subst he0
    simp [powModAux]
  | succ f ih =>
    intro base exp acc hexp
    unfold powModAux
    by_cases he0 : exp = 0
    · subst he0; simp
    · have hne : (exp == 0) ≠ true := by simp [he0]
      rw [if_neg hne]
      have hdiv : exp / 2 < 2 ^ f := by
        have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      rw [ih ((base * base) % m) (exp / 2) _ hdiv]
      have hbm : ((base * base) % m) ^ (exp / 2) % m = (base * base) ^ (exp / 2) % m :=
        (Nat.pow_mod (base * base) (exp / 2) m).symm
      by_cases hodd : exp % 2 = 1
      · have hob : (exp % 2 == 1) = true := beq_iff_eq.mpr hodd
        rw [if_pos hob]
        have hexp_eq : exp = 2 * (exp / 2) + 1 := by omega
        calc (((acc * base) % m) * ((base * base) % m) ^ (exp / 2)) % m
            = (((acc * base) % m) * (((base * base) % m) ^ (exp / 2) % m)) % m := by
                rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = (((acc * base) % m) * ((base * base) ^ (exp / 2) % m)) % m := by rw [hbm]
          _ = ((acc * base) * (base * base) ^ (exp / 2)) % m := by
                rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = (acc * base ^ exp) % m := by
                congr 1
                conv_rhs => rw [hexp_eq, pow_succ, pow_mul]
                ring
      · have hob : (exp % 2 == 1) ≠ true := by simp [hodd]
        rw [if_neg hob]
        have hexp_eq : exp = 2 * (exp / 2) := by omega
        calc (acc * ((base * base) % m) ^ (exp / 2)) % m
            = ((acc % m) * (((base * base) % m) ^ (exp / 2) % m)) % m := Nat.mul_mod _ _ _
          _ = ((acc % m) * ((base * base) ^ (exp / 2) % m)) % m := by rw [hbm]
          _ = (acc * (base * base) ^ (exp / 2)) % m := (Nat.mul_mod _ _ _).symm
          _ = (acc * base ^ exp) % m := by
                congr 1
                conv_rhs => rw [hexp_eq, pow_mul]
                ring

private def powMod (a e m : ℕ) : ℕ := powModAux m 10 (a % m) e 1

private lemma powMod_eq {a e m : ℕ} (he : e < 1024) : powMod a e m = a ^ e % m := by
  unfold powMod
  rw [powModAux_eq m 10 (a % m) e 1 (by omega)]
  simp [Nat.pow_mod]

private def minFacAux (n : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => n
  | d, f + 1 =>
    if n % d == 0 then d
    else minFacAux n (d + 1) f

private lemma minFacAux_le {n m d f : ℕ} (hd : d ≤ m) (hm : m ≤ n) (hf : d + f > n)
    (hdvd : m ∣ n) : minFacAux n d f ≤ m := by
  induction f generalizing d with
  | zero => omega
  | succ f ih =>
    unfold minFacAux
    split_ifs with h1
    · exact hd
    · rcases Nat.eq_or_lt_of_le hd with rfl | hlt
      · exact absurd (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd)) h1
      · exact ih (by omega) (by omega)

private lemma minFac_le_minFacAux {n d f : ℕ} (hn1 : 1 < n) (hd : 2 ≤ d) :
    n.minFac ≤ minFacAux n d f := by
  induction f generalizing d with
  | zero => exact Nat.minFac_le (by omega)
  | succ f ih =>
    unfold minFacAux
    split_ifs with h1
    · exact Nat.minFac_le_of_dvd hd (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact ih (by omega)

private lemma minFacAux_eq_minFac {n : ℕ} (hn1 : 1 < n) : minFacAux n 2 n = n.minFac := by
  apply le_antisymm
  · exact minFacAux_le (Nat.minFac_prime (by omega)).two_le (Nat.minFac_le (by omega))
      (by omega) (Nat.minFac_dvd n)
  · exact minFac_le_minFacAux hn1 (by omega)

private def sqCheck (n p : ℕ) : ℕ → Bool
  | 0 => true
  | q + 1 =>
    sqCheck n p q &&
      (!((n % ((q + 1) * (q + 1)) == 0) && isPrimeNat (q + 1)) ||
        powMod p q ((q + 1) * (q + 1)) == 1 % ((q + 1) * (q + 1)))

private lemma sqCheck_of_hyp {n p Q : ℕ} (hQ : Q ≤ 600)
    (hsq : ∀ q : ℕ, q.Prime → q ^ 2 ∣ n → p ^ (q - 1) ≡ 1 [MOD q ^ 2]) :
    sqCheck n p Q = true := by
  induction Q with
  | zero => rfl
  | succ q ih =>
    simp only [sqCheck, ih (by omega), Bool.true_and, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, beq_iff_eq]
    by_cases h1 : n % ((q + 1) * (q + 1)) = 0 ∧ isPrimeNat (q + 1) = true
    · right
      have hqp : (q + 1).Prime := prime_of_isPrimeNat h1.2
      have hdvd : (q + 1) ^ 2 ∣ n := by
        rw [sq]; exact Nat.dvd_of_mod_eq_zero h1.1
      have hmod := hsq (q + 1) hqp hdvd
      rw [powMod_eq (by omega), ← sq]
      simpa [Nat.ModEq] using hmod
    · left
      by_cases hd0 : n % ((q + 1) * (q + 1)) = 0
      · right
        cases hb : isPrimeNat (q + 1)
        · rfl
        · exact absurd ⟨hd0, hb⟩ h1
      · left
        exact beq_false_of_ne hd0

private def filterPs (n mf : ℕ) : ℕ → List ℕ
  | 0 => []
  | p + 1 =>
    let q := p + 1
    let rest := filterPs n mf p
    if Nat.ble 5 q && Nat.ble ((q + 2) * mf) n && ((n * n - 1) % q != 0) &&
        (Nat.gcd n q == 1) && isPrimeNat q &&
        (powMod q (n - 1) n == 1 % n) && sqCheck n q 25 then
      q :: rest
    else rest

private lemma mem_filterPs {n mf P p : ℕ} (hn600 : n ≤ 600)
    (hpP : p ≤ P) (hp5 : 5 ≤ p) (hp : p.Prime) (hcop : Nat.Coprime n p)
    (hmf : (p + 2) * mf ≤ n) (hferm : p ^ (n - 1) ≡ 1 [MOD n]) (hndvd : ¬ p ∣ n ^ 2 - 1)
    (hsq : ∀ q : ℕ, q.Prime → q ^ 2 ∣ n → p ^ (q - 1) ≡ 1 [MOD q ^ 2]) :
    p ∈ filterPs n mf P := by
  induction P with
  | zero => omega
  | succ k ih =>
    unfold filterPs
    dsimp only
    rcases Nat.eq_or_lt_of_le hpP with rfl | hlt
    · have h5 : Nat.ble 5 (k + 1) = true := Nat.ble_eq.mpr hp5
      have hpr := isPrimeNat_of_prime hp
      have hgcd : (Nat.gcd n (k + 1) == 1) = true := beq_iff_eq.mpr hcop
      have hle : Nat.ble ((k + 1 + 2) * mf) n = true := Nat.ble_eq.mpr hmf
      have hfm : (powMod (k + 1) (n - 1) n == 1 % n) = true := by
        rw [powMod_eq (by omega)]; exact beq_iff_eq.mpr hferm
      have hnd : ((n * n - 1) % (k + 1) != 0) = true := by
        rw [bne_iff_ne]
        intro h0
        apply hndvd
        rw [sq]; exact Nat.dvd_of_mod_eq_zero h0
      have hsqb := sqCheck_of_hyp (Q := 25) (by omega) hsq
      rw [h5, hle, hnd, hgcd, hpr, hfm, hsqb]
      simp
    · have hmem := ih (by omega)
      split_ifs
      · exact List.mem_cons_of_mem _ hmem
      · exact hmem

private def checkN (n : ℕ) : Bool :=
  if Nat.ble 301 n && (n % 2 == 1) && (!isPrimeNat n) then
    let mf := minFacAux n 2 n
    let m := n / mf
    let ps := filterPs n mf m
    match ps with
    | [] => true
    | _ :: _ =>
      let row := pascalRow mf m
      ps.all (fun p => anyBucketFrom mf m p row 0 10)
  else true

private lemma checkN_spec {n p : ℕ} (hn300 : 300 < n) (hn600 : n ≤ 600)
    (hchk : checkN n = true) (hnp : ¬ n.Prime) (hodd : Odd n)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hcop : Nat.Coprime n p)
    (hmf : (p + 2) * n.minFac ≤ n) (hferm : p ^ (n - 1) ≡ 1 [MOD n])
    (hndvd : ¬ p ∣ n ^ 2 - 1)
    (hsq : ∀ q : ℕ, q.Prime → q ^ 2 ∣ n → p ^ (q - 1) ≡ 1 [MOD q ^ 2]) :
    ∃ a : ℕ, bucketListFrob n.minFac (n / n.minFac) p a 0 0
      (pascalRow n.minFac (n / n.minFac)) ≠ 0 := by
  have h301 : Nat.ble 301 n = true := Nat.ble_eq.mpr (by omega)
  have hmodb : (n % 2 == 1) = true := beq_iff_eq.mpr (Nat.odd_iff.mp hodd)
  have hnpb : (!isPrimeNat n) = true := by
    cases hb : isPrimeNat n
    · rfl
    · exact absurd (prime_of_isPrimeNat hb) hnp
  have hmf_eq : minFacAux n 2 n = n.minFac := minFacAux_eq_minFac (by omega)
  have hmf_pos : 0 < n.minFac := Nat.minFac_pos n
  have hpm : p ≤ n / n.minFac := by
    rw [Nat.le_div_iff_mul_le hmf_pos]
    nlinarith
  have hmem : p ∈ filterPs n n.minFac (n / n.minFac) :=
    mem_filterPs hn600 hpm hp5 hp hcop hmf hferm hndvd hsq
  unfold checkN at hchk
  rw [h301, hmodb, hnpb, hmf_eq] at hchk
  dsimp only at hchk
  cases hps : filterPs n n.minFac (n / n.minFac) with
  | nil =>
    rw [hps] at hmem
    cases hmem
  | cons q0 qs =>
    rw [hps] at hchk hmem
    have hall : anyBucketFrom n.minFac (n / n.minFac) p
        (pascalRow n.minFac (n / n.minFac)) 0 10 = true :=
      List.all_eq_true.mp hchk p hmem
    exact anyBucketFrom_spec hall

private def checkRange : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, len + 1 => checkN lo && checkRange (lo + 1) len

private lemma checkRange_spec {lo len n : ℕ} (h : checkRange lo len = true)
    (hlo : lo ≤ n) (hhi : n < lo + len) : checkN n = true := by
  induction len generalizing lo with
  | zero => omega
  | succ k ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
    · exact h.1
    · exact ih h.2 (by omega) (by omega)

private lemma h_chk_301_350 : checkRange 301 50 = true := by decide +kernel
private lemma h_chk_351_400 : checkRange 351 50 = true := by decide +kernel
private lemma h_chk_401_450 : checkRange 401 50 = true := by decide +kernel
private lemma h_chk_451_500 : checkRange 451 50 = true := by decide +kernel
private lemma h_chk_501_550 : checkRange 501 50 = true := by decide +kernel
private lemma h_chk_551_600 : checkRange 551 50 = true := by decide +kernel

private lemma h_chk_all {n : ℕ} (hlo : 300 < n) (hhi : n ≤ 600) : checkN n = true := by
  by_cases h1 : n < 351
  · exact checkRange_spec h_chk_301_350 (by omega) (by omega)
  · by_cases h2 : n < 401
    · exact checkRange_spec h_chk_351_400 (by omega) (by omega)
    · by_cases h3 : n < 451
      · exact checkRange_spec h_chk_401_450 (by omega) (by omega)
      · by_cases h4 : n < 501
        · exact checkRange_spec h_chk_451_500 (by omega) (by omega)
        · by_cases h5 : n < 551
          · exact checkRange_spec h_chk_501_550 (by omega) (by omega)
          · exact checkRange_spec h_chk_551_600 (by omega) (by omega)

private lemma solution_impl : OMA.R_wp_agrawal_s_conjecture_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro n p hn300 hn600 hn1 hnp hodd hp hp5 hcop _ hodd_mf _ _ hferm hsq hpoly
  by_contra hndvd
  have hmf_odd : (p + 2) * n.minFac ≤ n := hodd_mf hodd
  have hchk := h_chk_all hn300 hn600
  obtain ⟨a, ha_ne⟩ :=
    checkN_spec hn300 hn600 hchk hnp hodd hp hp5 hcop hmf_odd hferm hndvd hsq
  set q := n.minFac
  set m := n / q
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_pos : 0 < q := hq_prime.pos
  have hq_dvd : q ∣ n := Nat.minFac_dvd n
  have hqm : q * m = n := Nat.mul_div_cancel' hq_dvd
  have hq_odd : Odd q := by
    rw [Nat.odd_iff]
    have hn_odd := Nat.odd_iff.mp hodd
    rw [← hqm, Nat.mul_mod] at hn_odd
    rcases Nat.mod_two_eq_zero_or_one q with h | h <;> simp [h] at hn_odd ⊢
  have hm_odd : Odd m := by
    rw [Nat.odd_iff]
    have hn_odd := Nat.odd_iff.mp hodd
    rw [← hqm, Nat.mul_mod] at hn_odd
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h] at hn_odd ⊢
  have hdvd1 : (Polynomial.X : Polynomial (ZMod n)) ^ p - 1 ∣
      (Polynomial.X - 1) ^ n - (Polynomial.X ^ n - 1) :=
    dvd_trans (dvd_pow_self _ hq_pos.ne') hpoly
  obtain ⟨g0, hg0⟩ := hdvd1
  let φ : Polynomial (ZMod n) →+* Polynomial (ZMod q) :=
    Polynomial.mapRingHom (ZMod.castHom hq_dvd (ZMod q))
  have hg1 : ((Polynomial.X - 1 : Polynomial (ZMod q)) ^ n - (Polynomial.X ^ n - 1)) =
      (Polynomial.X ^ p - 1) * φ g0 := by
    have h := congrArg φ hg0
    simpa only [φ, map_sub, map_pow, map_one, map_mul, Polynomial.coe_mapRingHom,
      Polynomial.map_X] using h
  have hfrob : ((Polynomial.X - 1 : Polynomial (ZMod q)) ^ n - (Polynomial.X ^ n - 1)) =
      (Polynomial.X ^ q - 1 : Polynomial (ZMod q)) ^ m - (Polynomial.X ^ (q * m) - 1) := by
    rw [← hqm, pow_mul, sub_one_pow_prime hq_prime hq_odd]
  rw [hfrob] at hg1
  set g := φ g0
  set N := max (g.natDegree + p + 1) (q * m + 1)
  have hNg : g.natDegree + p < N := by omega
  have hNqm : q * m < N := by omega
  have hcast := bucketListFrob_eq_bucketSum (q := q) (m := m) (r := p) (a := a) hq_pos hm_odd hNqm
  rw [hg1, bucketSum_mul_X_pow_sub_one g hNg] at hcast
  have hmod0 : bucketListFrob q m p a 0 0 (pascalRow q m) % q = 0 :=
    Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ q).mp hcast)
  have hlt := bucketListFrob_lt q m p a hq_pos (pascalRow q m) 0 0 hq_pos
  rw [Nat.mod_eq_of_lt hlt] at hmod0
  exact ha_ne hmod0

end AgrawalR1H3R1H1R1H2R1H1

theorem OMA.solution : OMA.R_wp_agrawal_s_conjecture_R1_H3_R1_H1_R1_H2_R1.H1 :=
  AgrawalR1H3R1H1R1H2R1H1.solution_impl
