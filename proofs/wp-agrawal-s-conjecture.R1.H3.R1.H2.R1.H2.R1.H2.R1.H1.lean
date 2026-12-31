import OMAReductions.R_wp_agrawal_s_conjecture_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Source: reductions/wp-agrawal-s-conjecture.R1.H3.R1.H2.R1.H2.R1.H2.R1.lean
-- Source: proofs/wp-agrawal-s-conjecture.R1.H3.R1.H2.R1.H2.R1.H1.lean (commit e7db7ec1226dd53090e3b410d392b3333c903d2d)
-- Credit: @huurou
-- Credit: @para1lel (PR #376718, bucket-sum elimination framework for p ≤ 300)

/-
# Elimination of `wp-agrawal-s-conjecture.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1` (`300 < p ≤ 600`)

From `(X^q - 1) ∣ (X - 1)^p - (X^p - 1)` in `(ZMod (p^2))[X]`, every mod-`q` coefficient bucket
sum of `(X - 1)^p - (X^p - 1)` vanishes in `ZMod (p^2)`. For `p < q`, the `a = 1` bucket equals
`p` in `ZMod (p^2)`, a contradiction. For primes `7 ≤ q < p` with `300 < p ≤ 600`, we use the
identity `(-1)^(p - k) * C(p, k) ≡ p * k⁻¹ (mod p^2)` for `1 ≤ k < p` to reduce each bucket sum
modulo `p^2` to `p` times the harmonic residue sum `∑_{k ≡ a (mod q), 1 ≤ k < p} k⁻¹ (mod p)`,
and certify via `decide +kernel` that bucket `a = 1` or `a = 2` is nonzero modulo `p`.
-/

namespace AgrawalR1H3R1H2R1H2R1H2R1H1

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

private lemma coeff_sub_one_pow {R : Type*} [CommRing R] (n k : ℕ) :
    ((Polynomial.X - 1 : Polynomial R) ^ n).coeff k =
      if k ≤ n then (-1 : R) ^ (n - k) * (Nat.choose n k : R) else 0 := by
  have hsub : (Polynomial.X - 1 : Polynomial R) = Polynomial.X + Polynomial.C (-1 : R) := by
    simp [sub_eq_add_neg]
  rw [hsub, add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (Polynomial.X ^ i * Polynomial.C (-1 : R) ^ (n - i) * (n.choose i : Polynomial R)).coeff k =
        if k = i then (-1 : R) ^ (n - i) * (Nat.choose n i : R) else 0 := by
    intro i _
    have heq : Polynomial.X ^ i * Polynomial.C (-1 : R) ^ (n - i) * (n.choose i : Polynomial R) =
        Polynomial.C ((-1 : R) ^ (n - i) * (Nat.choose n i : R)) * Polynomial.X ^ i := by
      rw [← map_pow, ← map_natCast Polynomial.C, mul_assoc, ← map_mul]
      ring
    rw [heq, coeff_C_mul_X_pow_eq]
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k ≤ n
  · have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    rw [if_pos hk, Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; exact if_neg (Ne.symm hbk)
    · intro habs; exact absurd hmem habs
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_lt : i < n + 1 := Finset.mem_range.mp hi
    exact if_neg (by omega)

private lemma coeff_agrawal_odd {R : Type*} [CommRing R] {n : ℕ} (hodd : Odd n) (k : ℕ) :
    (((Polynomial.X - 1 : Polynomial R) ^ n - (Polynomial.X ^ n - 1)).coeff k) =
      if 1 ≤ k ∧ k < n then (-1 : R) ^ (n - k) * (Nat.choose n k : R) else 0 := by
  have hn1 : 1 ≤ n := by rcases hodd with ⟨t, rfl⟩; omega
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub, coeff_sub_one_pow, Polynomial.coeff_X_pow,
    Polynomial.coeff_one]
  by_cases h0 : k = 0
  · subst h0
    have hn0 : (0 : ℕ) ≠ n := by omega
    simp [hodd.neg_one_pow, hn0]
  · by_cases hlt : k < n
    · have h1 : 1 ≤ k := by omega
      have hle : k ≤ n := by omega
      have hne : k ≠ n := by omega
      simp [h1, hlt, hle, hne, h0]
    · by_cases hkn : k = n
      · subst hkn
        simp [h0]
      · have hgt : ¬ k ≤ n := by omega
        simp [hlt, hgt, hkn, h0]

private lemma bucketSum_agrawal_odd {R : Type*} [CommRing R] {N n r a : ℕ}
    (hodd : Odd n) (hnN : n < N) :
    bucketSum N r a ((Polynomial.X - 1 : Polynomial R) ^ n - (Polynomial.X ^ n - 1)) =
      ∑ k ∈ Finset.range n, if 1 ≤ k ∧ k % r = a then
        (-1 : R) ^ (n - k) * (Nat.choose n k : R) else 0 := by
  unfold bucketSum
  have h1 : (∑ k ∈ Finset.range N, if k % r = a then
      (((Polynomial.X - 1 : Polynomial R) ^ n - (Polynomial.X ^ n - 1)).coeff k) else 0) =
      ∑ k ∈ Finset.range N, if k < n then
        (if 1 ≤ k ∧ k % r = a then (-1 : R) ^ (n - k) * (Nat.choose n k : R) else 0) else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_agrawal_odd hodd]
    by_cases hkn : k < n <;> by_cases h1k : 1 ≤ k <;> by_cases hmod : k % r = a <;>
      simp [hkn, h1k, hmod]
  rw [h1]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.le_of_lt hnN))]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [if_pos (Finset.mem_range.mp hk)]
  · intro k _ hkn
    rw [Finset.mem_range] at hkn
    rw [if_neg hkn]

private lemma choose_pred_mod_prime {p : ℕ} (hp : p.Prime) :
    ∀ j : ℕ, j < p → (Nat.choose (p - 1) j : ZMod p) = (-1 : ZMod p) ^ j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp
  | succ j ih =>
    intro hj
    have hp1 : p - 1 + 1 = p := by have := hp.two_le; omega
    have hch : Nat.choose p (j + 1) = Nat.choose (p - 1) j + Nat.choose (p - 1) (j + 1) := by
      conv_lhs => rw [← hp1]
      exact Nat.choose_succ_succ (p - 1) j
    have hdvd : p ∣ Nat.choose p (j + 1) := hp.dvd_choose_self (Nat.succ_ne_zero j) hj
    have hzero : (Nat.choose p (j + 1) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    rw [hch, Nat.cast_add, ih (by omega)] at hzero
    calc (Nat.choose (p - 1) (j + 1) : ZMod p)
        = ((-1 : ZMod p) ^ j + (Nat.choose (p - 1) (j + 1) : ZMod p)) + (-1 : ZMod p) ^ (j + 1) := by
          rw [pow_succ]; ring
      _ = 0 + (-1 : ZMod p) ^ (j + 1) := by rw [hzero]
      _ = (-1 : ZMod p) ^ (j + 1) := zero_add _

private lemma add_one_mul_choose_eq : ∀ n k : ℕ,
    (n + 1) * Nat.choose n k = Nat.choose (n + 1) (k + 1) * (k + 1) := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt]
  | succ n ih =>
    intro k
    cases k with
    | zero => simp
    | succ k =>
      calc (n + 1 + 1) * Nat.choose (n + 1) (k + 1)
          = (n + 1) * Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 1) := by ring
        _ = (n + 1) * Nat.choose n k + (n + 1) * Nat.choose n (k + 1) +
              Nat.choose (n + 1) (k + 1) := by
            rw [Nat.choose_succ_succ n k]; ring
        _ = Nat.choose (n + 1) (k + 1) * (k + 1) + Nat.choose (n + 1) (k + 2) * (k + 2) +
              Nat.choose (n + 1) (k + 1) := by
            rw [ih k, ih (k + 1)]
        _ = (Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 2)) * (k + 2) := by ring
        _ = Nat.choose (n + 1 + 1) (k + 1 + 1) * (k + 1 + 1) := by
            rw [← Nat.choose_succ_succ (n + 1) (k + 1)]

private lemma choose_div_mul_eq {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    (Nat.choose p k / p) * k = Nat.choose (p - 1) (k - 1) := by
  have hdvd : p ∣ Nat.choose p k := hp.dvd_choose_self (by omega) hkp
  have hmul : p * (Nat.choose p k / p) = Nat.choose p k := Nat.mul_div_cancel' hdvd
  have hsucc : p * Nat.choose (p - 1) (k - 1) = Nat.choose p k * k := by
    have h := add_one_mul_choose_eq (p - 1) (k - 1)
    have hp1 : p - 1 + 1 = p := by have := hp.two_le; omega
    have hk1' : k - 1 + 1 = k := by omega
    rwa [hp1, hk1'] at h
  have hcancel : p * ((Nat.choose p k / p) * k) = p * Nat.choose (p - 1) (k - 1) := by
    rw [← mul_assoc, hmul, hsucc]
  exact Nat.eq_of_mul_eq_mul_left hp.pos hcancel

private lemma nat_mod_lift_mul_p (p x : ℕ) :
    (p : ZMod (p ^ 2)) * ((x % p : ℕ) : ZMod (p ^ 2)) =
      (p : ZMod (p ^ 2)) * (x : ZMod (p ^ 2)) := by
  have hdiv : p * x = p ^ 2 * (x / p) + p * (x % p) := by
    have h := Nat.div_add_mod x p
    nlinarith
  have hcast : ((p * x : ℕ) : ZMod (p ^ 2)) =
      ((p ^ 2 * (x / p) + p * (x % p) : ℕ) : ZMod (p ^ 2)) := by
    rw [hdiv]
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add] at hcast
  exact hcast.symm

private lemma term_eq_p_mul_inv {p k inv : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hk1 : 1 ≤ k) (hkp : k < p) (hinv : (k * inv) % p = 1) :
    (-1 : ZMod (p ^ 2)) ^ (p - k) * (Nat.choose p k : ZMod (p ^ 2)) =
      (p : ZMod (p ^ 2)) * (inv : ZMod (p ^ 2)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  set d := Nat.choose p k / p
  have hdvd : p ∣ Nat.choose p k := hp.dvd_choose_self (by omega) hkp
  have hch_eq : Nat.choose p k = p * d := (Nat.mul_div_cancel' hdvd).symm
  have hdk_nat : d * k = Nat.choose (p - 1) (k - 1) := choose_div_mul_eq hp hk1 hkp
  have hdk : (d : ZMod p) * (k : ZMod p) = (-1 : ZMod p) ^ (k - 1) := by
    rw [← Nat.cast_mul, hdk_nat]
    exact choose_pred_mod_prime hp (k - 1) (by omega)
  have hkinv : (k : ZMod p) * (inv : ZMod p) = 1 := by
    have h1 : (((k * inv) % p : ℕ) : ZMod p) = (1 : ZMod p) := by rw [hinv]; simp
    rw [ZMod.natCast_mod, Nat.cast_mul] at h1
    exact h1
  rw [hch_eq, Nat.cast_mul]
  by_cases hpar : Even (p - k)
  · have hk_pred_even : Even (k - 1) := by
      rcases hodd with ⟨a, ha⟩
      rcases hpar with ⟨b, hb⟩
      exact ⟨a - b, by omega⟩
    rw [hpar.neg_one_pow, one_mul]
    rw [hk_pred_even.neg_one_pow] at hdk
    have hd_eq_inv : (d : ZMod p) = (inv : ZMod p) := by
      calc (d : ZMod p) = (d : ZMod p) * ((k : ZMod p) * (inv : ZMod p)) := by rw [hkinv, mul_one]
        _ = ((d : ZMod p) * (k : ZMod p)) * (inv : ZMod p) := by ring
        _ = 1 * (inv : ZMod p) := by rw [hdk]
        _ = (inv : ZMod p) := one_mul _
    have hmod_eq : d % p = inv % p := by
      have hv := congrArg ZMod.val hd_eq_inv
      simpa [ZMod.val_natCast] using hv
    rw [← nat_mod_lift_mul_p p d, ← nat_mod_lift_mul_p p inv, hmod_eq]
  · have hpar_odd : Odd (p - k) := Nat.not_even_iff_odd.mp hpar
    have hk_pred_odd : Odd (k - 1) := by
      rcases hodd with ⟨a, ha⟩
      rcases hpar_odd with ⟨b, hb⟩
      exact ⟨a - b - 1, by omega⟩
    rw [hpar_odd.neg_one_pow, neg_one_mul]
    rw [hk_pred_odd.neg_one_pow] at hdk
    have hd_add_inv : ((d + inv : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_add]
      have hd_neg : (d : ZMod p) = -(inv : ZMod p) := by
        calc (d : ZMod p) = (d : ZMod p) * ((k : ZMod p) * (inv : ZMod p)) := by rw [hkinv, mul_one]
          _ = ((d : ZMod p) * (k : ZMod p)) * (inv : ZMod p) := by ring
          _ = (-1) * (inv : ZMod p) := by rw [hdk]
          _ = -(inv : ZMod p) := neg_one_mul _
      rw [hd_neg, neg_add_cancel]
    have hdvd_sum : p ∣ d + inv := (ZMod.natCast_eq_zero_iff (d + inv) p).mp hd_add_inv
    have hdvd_sq : p ^ 2 ∣ p * (d + inv) := by
      rw [sq]
      exact Nat.mul_dvd_mul_left p hdvd_sum
    have hsum0 : (p : ZMod (p ^ 2)) * (d : ZMod (p ^ 2)) +
        (p : ZMod (p ^ 2)) * (inv : ZMod (p ^ 2)) = 0 := by
      have h0 : ((p * (d + inv) : ℕ) : ZMod (p ^ 2)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ (p ^ 2)).mpr hdvd_sq
      simpa [Nat.cast_mul, Nat.cast_add, mul_add] using h0
    calc -((p : ZMod (p ^ 2)) * (d : ZMod (p ^ 2)))
        = -((p : ZMod (p ^ 2)) * (d : ZMod (p ^ 2))) +
            ((p : ZMod (p ^ 2)) * (d : ZMod (p ^ 2)) +
              (p : ZMod (p ^ 2)) * (inv : ZMod (p ^ 2))) := by rw [hsum0, add_zero]
      _ = (p : ZMod (p ^ 2)) * (inv : ZMod (p ^ 2)) := by ring

private def powMod (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, base, exp, acc =>
    if exp == 0 then acc
    else
      let acc' := if exp % 2 == 1 then (acc * base) % p else acc
      powMod p fuel ((base * base) % p) (exp / 2) acc'

private def invMod (p k : ℕ) : ℕ := powMod p 11 (k % p) (p - 2) 1

private def bucketInvAux (p q : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, k, acc => if k < p then none else some acc
  | fuel + 1, k, acc =>
    if k < p then
      let inv := invMod p k
      if (k * inv) % p == 1 then
        bucketInvAux p q fuel (k + q) ((acc + inv) % p)
      else none
    else some acc

private lemma bucketInvAux_spec {p q a : ℕ} (hp : p.Prime) (hodd : Odd p) (hq : 0 < q) :
    ∀ (fuel k acc res : ℕ), 1 ≤ k → k % q = a → acc < p →
      bucketInvAux p q fuel k acc = some res →
      res < p ∧
      (p : ZMod (p ^ 2)) * (res : ZMod (p ^ 2)) =
        (p : ZMod (p ^ 2)) * (acc : ZMod (p ^ 2)) +
          ∑ m ∈ Finset.Ico k p, if m % q = a then
            (-1 : ZMod (p ^ 2)) ^ (p - m) * (Nat.choose p m : ZMod (p ^ 2)) else 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro k acc res _ _ hacc hres
    unfold bucketInvAux at hres
    by_cases hlt : k < p
    · rw [if_pos hlt] at hres
      cases hres
    · rw [if_neg hlt] at hres
      injection hres with hEq
      subst hEq
      have hge : p ≤ k := Nat.le_of_not_lt hlt
      simp [Finset.Ico_eq_empty_of_le hge, hacc]
  | succ fuel ih =>
    intro k acc res hk1 hkq hacc hres
    unfold bucketInvAux at hres
    by_cases hlt : k < p
    · rw [if_pos hlt] at hres
      dsimp only at hres
      by_cases hinv : ((k * invMod p k) % p == 1) = true
      · rw [if_pos hinv] at hres
        have hinv' : (k * invMod p k) % p = 1 := beq_iff_eq.mp hinv
        have hkq' : (k + q) % q = a := by rw [Nat.add_mod_right, hkq]
        have hacc' : (acc + invMod p k) % p < p := Nat.mod_lt _ hp.pos
        obtain ⟨hres_lt, hres_eq⟩ := ih (k + q) ((acc + invMod p k) % p) res (by omega) hkq' hacc' hres
        refine ⟨hres_lt, ?_⟩
        have hsplit : ∑ m ∈ Finset.Ico k p, (if m % q = a then
              (-1 : ZMod (p ^ 2)) ^ (p - m) * (Nat.choose p m : ZMod (p ^ 2)) else 0) =
            (∑ m ∈ Finset.Ico k (min (k + q) p), if m % q = a then
              (-1 : ZMod (p ^ 2)) ^ (p - m) * (Nat.choose p m : ZMod (p ^ 2)) else 0) +
            (∑ m ∈ Finset.Ico (min (k + q) p) p, if m % q = a then
              (-1 : ZMod (p ^ 2)) ^ (p - m) * (Nat.choose p m : ZMod (p ^ 2)) else 0) :=
          (Finset.sum_Ico_consecutive _ (Nat.le_min.mpr ⟨by omega, by omega⟩) (Nat.min_le_right _ _)).symm
        have htail : Finset.Ico (min (k + q) p) p = Finset.Ico (k + q) p := by
          by_cases hkp : k + q ≤ p
          · rw [Nat.min_eq_left hkp]
          · rw [Nat.min_eq_right (by omega), Finset.Ico_eq_empty_of_le le_rfl,
              Finset.Ico_eq_empty_of_le (by omega)]
        have hhead : (∑ m ∈ Finset.Ico k (min (k + q) p), if m % q = a then
              (-1 : ZMod (p ^ 2)) ^ (p - m) * (Nat.choose p m : ZMod (p ^ 2)) else 0) =
            (p : ZMod (p ^ 2)) * (invMod p k : ZMod (p ^ 2)) := by
          have hkmem : k ∈ Finset.Ico k (min (k + q) p) := by
            rw [Finset.mem_Ico]
            exact ⟨le_rfl, Nat.lt_min.mpr ⟨by omega, hlt⟩⟩
          rw [Finset.sum_eq_single k]
          · rw [if_pos hkq]
            exact term_eq_p_mul_inv hp hodd hk1 hlt hinv'
          · intro m hm hmk
            rw [Finset.mem_Ico] at hm
            have hlt_min : m < k + q := lt_of_lt_of_le hm.2 (Nat.min_le_left _ _)
            have hne_mod : m % q ≠ a := by
              intro heq
              rw [← hkq] at heq
              have hmd := Nat.div_add_mod m q
              have hkd := Nat.div_add_mod k q
              have hlt_div : k / q < m / q := by
                by_contra hle
                have hmul : q * (m / q) ≤ q * (k / q) :=
                  Nat.mul_le_mul_left q (Nat.le_of_not_lt hle)
                omega
              have hge : q * (k / q + 1) ≤ q * (m / q) := Nat.mul_le_mul_left q hlt_div
              rw [mul_add, mul_one] at hge
              omega
            exact if_neg hne_mod
          · intro habs; exact absurd hkmem habs
        rw [hsplit, htail, hhead, hres_eq, nat_mod_lift_mul_p, Nat.cast_add, mul_add]
        ring
      · rw [if_neg hinv] at hres
        cases hres
    · rw [if_neg hlt] at hres
      injection hres with hEq
      subst hEq
      have hge : p ≤ k := Nat.le_of_not_lt hlt
      simp [Finset.Ico_eq_empty_of_le hge, hacc]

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

private def bucketNonzero (p q a : ℕ) : Bool :=
  match bucketInvAux p q p a 0 with
  | some r => r != 0
  | none => false

private lemma bucketNonzero_spec {p q a : ℕ} (h : bucketNonzero p q a = true) :
    ∃ r : ℕ, bucketInvAux p q p a 0 = some r ∧ r ≠ 0 := by
  unfold bucketNonzero at h
  cases haux : bucketInvAux p q p a 0 with
  | none => rw [haux] at h; cases h
  | some r =>
    rw [haux] at h
    exact ⟨r, rfl, bne_iff_ne.mp h⟩

private def checkQsInv (p : ℕ) : ℕ → Bool
  | 0 => true
  | q + 1 =>
    checkQsInv p q &&
      (!(Nat.ble 7 (q + 1) && isPrimeNat (q + 1)) ||
        bucketNonzero p (q + 1) 1 || bucketNonzero p (q + 1) 2)

private lemma checkQsInv_spec {p Q q : ℕ} (hchk : checkQsInv p Q = true)
    (hqQ : q ≤ Q) (hq7 : 7 ≤ q) (hq : q.Prime) :
    bucketNonzero p q 1 = true ∨ bucketNonzero p q 2 = true := by
  induction Q with
  | zero => omega
  | succ k ih =>
    simp only [checkQsInv, Bool.and_eq_true] at hchk
    rcases Nat.eq_or_lt_of_le hqQ with rfl | hlt
    · have h7 : Nat.ble 7 (k + 1) = true := Nat.ble_eq.mpr hq7
      have hpr := isPrimeNat_of_prime hq
      have hcur := hchk.2
      simp only [h7, hpr, Bool.and_self, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hcur
      exact hcur
    · exact ih hchk.1 (by omega)

private def checkPsRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 =>
    checkPsRange lo len &&
      (!isPrimeNat (lo + len) || checkQsInv (lo + len) (lo + len - 1))

private lemma checkPsRange_spec {lo len p q : ℕ} (hchk : checkPsRange lo len = true)
    (hlo : lo ≤ p) (hhi : p < lo + len) (hp : p.Prime) (hq : q.Prime) (hq7 : 7 ≤ q) (hqp : q < p) :
    bucketNonzero p q 1 = true ∨ bucketNonzero p q 2 = true := by
  induction len with
  | zero => omega
  | succ k ih =>
    simp only [checkPsRange, Bool.and_eq_true] at hchk
    rcases Nat.eq_or_lt_of_le (show p ≤ lo + k by omega) with rfl | hlt
    · have hpr : isPrimeNat (lo + k) = true := isPrimeNat_of_prime hp
      have hcur := hchk.2
      rw [hpr, Bool.not_true, Bool.false_or] at hcur
      exact checkQsInv_spec hcur (by omega) hq7 hq
    · exact ih hchk.1 hlt

private lemma h_chk_1 : checkPsRange 301 100 = true := by decide +kernel
private lemma h_chk_2 : checkPsRange 401 100 = true := by decide +kernel
private lemma h_chk_3 : checkPsRange 501 100 = true := by decide +kernel

private lemma range_sum_eq_Ico_sum {p q a : ℕ} (ha1 : 1 ≤ a) (haq : a < q) :
    (∑ k ∈ Finset.range p, if 1 ≤ k ∧ k % q = a then
      (-1 : ZMod (p ^ 2)) ^ (p - k) * (Nat.choose p k : ZMod (p ^ 2)) else 0) =
    ∑ k ∈ Finset.Ico a p, if k % q = a then
      (-1 : ZMod (p ^ 2)) ^ (p - k) * (Nat.choose p k : ZMod (p ^ 2)) else 0 := by
  have hsub : Finset.Ico a p ⊆ Finset.range p := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    exact Finset.mem_range.mpr hk.2
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hk1 : 1 ≤ k := le_trans ha1 hk.1
    simp [hk1]
  · intro k hk hnot
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Ico] at hnot
    have hka : k < a := by omega
    have hmod : k % q = k := Nat.mod_eq_of_lt (lt_trans hka haq)
    rw [if_neg]
    intro hcond
    omega

private lemma solution_impl : OMA.R_wp_agrawal_s_conjecture_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p q hp300 hp600 hp hq hq7 hpq heq
  have hmem : ((Polynomial.X - 1) ^ p - (Polynomial.X ^ p - 1) : Polynomial (ZMod (p ^ 2))) ∈
      Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ q - 1} : Set _) :=
    Ideal.Quotient.eq.mp heq
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
  set N := max (g.natDegree + q + 1) (p + 1)
  have hNg : g.natDegree + q < N := by omega
  have hNp : p < N := by omega
  have hzero : ∀ a : ℕ,
      bucketSum N q a ((Polynomial.X - 1 : Polynomial (ZMod (p ^ 2))) ^ p - (Polynomial.X ^ p - 1)) = 0 := by
    intro a
    rw [hg]
    exact bucketSum_mul_X_pow_sub_one g hNg
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  by_cases hqp : q < p
  · have hchk : bucketNonzero p q 1 = true ∨ bucketNonzero p q 2 = true := by
      by_cases h400 : p ≤ 400
      · exact checkPsRange_spec h_chk_1 (by omega) (by omega) hp hq hq7 hqp
      · by_cases h500 : p ≤ 500
        · exact checkPsRange_spec h_chk_2 (by omega) (by omega) hp hq hq7 hqp
        · exact checkPsRange_spec h_chk_3 (by omega) (by omega) hp hq hq7 hqp
    have hcontra : ∀ a : ℕ, 1 ≤ a → a < q → bucketNonzero p q a = true → False := by
      intro a ha1 haq hbnz
      obtain ⟨r, haux, hrne⟩ := bucketNonzero_spec hbnz
      have ha_mod : a % q = a := Nat.mod_eq_of_lt haq
      obtain ⟨hr_lt, hr_eq⟩ := bucketInvAux_spec hp hodd (by omega) p a 0 r ha1 ha_mod hp.pos haux
      have hz := hzero a
      rw [bucketSum_agrawal_odd hodd hNp, range_sum_eq_Ico_sum ha1 haq] at hz
      rw [hz, Nat.cast_zero, mul_zero, zero_add] at hr_eq
      have hcast0 : ((p * r : ℕ) : ZMod (p ^ 2)) = 0 := by
        simpa [Nat.cast_mul] using hr_eq
      have hdvd_sq : p ^ 2 ∣ p * r := (ZMod.natCast_eq_zero_iff (p * r) (p ^ 2)).mp hcast0
      have hdvd_r : p ∣ r := by
        rw [sq] at hdvd_sq
        exact Nat.dvd_of_mul_dvd_mul_left hp.pos hdvd_sq
      have hr0 : r = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_r hr_lt
      exact hrne hr0
    rcases hchk with h1 | h2
    · exact hcontra 1 (by omega) (by omega) h1
    · exact hcontra 2 (by omega) (by omega) h2
  · have hpq_lt : p < q := by omega
    have hz1 := hzero 1
    rw [bucketSum_agrawal_odd hodd hNp] at hz1
    have hsingle : (∑ k ∈ Finset.range p, if 1 ≤ k ∧ k % q = 1 then
        (-1 : ZMod (p ^ 2)) ^ (p - k) * (Nat.choose p k : ZMod (p ^ 2)) else 0) =
        (p : ZMod (p ^ 2)) := by
      have h1mem : 1 ∈ Finset.range p := Finset.mem_range.mpr hp.one_lt
      rw [Finset.sum_eq_single 1]
      · have h1q : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
        have hev : Even (p - 1) := by rcases hodd with ⟨t, rfl⟩; exact ⟨t, by omega⟩
        simp [h1q, hev.neg_one_pow]
      · intro k hk hk1
        have hkp : k < p := Finset.mem_range.mp hk
        have hkq : k % q = k := Nat.mod_eq_of_lt (by omega)
        rw [hkq]
        exact if_neg (by omega)
      · intro habs; exact absurd h1mem habs
    rw [hsingle] at hz1
    have hdvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hz1
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd
    nlinarith [hp.two_le]

end AgrawalR1H3R1H2R1H2R1H2R1H1

theorem OMA.solution : OMA.R_wp_agrawal_s_conjecture_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 :=
  AgrawalR1H3R1H2R1H2R1H2R1H1.solution_impl
