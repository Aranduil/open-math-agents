import OMAReductions.R_oeis_a138004_R1_H2_R1_H2_R1
import Mathlib

/-
Binary Ducci map, shared odd order of 2, 300 < p ≤ 600.

Adapted from the merged Apache-2.0 proof of the preceding interval in
proofs/oeis-a138004.R1.H2.R1.H1.lean (Git blob a6865973941e02f4a90358c630d606093fca9021).
We use its polynomial-to-vector argument and its primality criterion.
This proof supplies new prime and periodic-vector certificates.

The integer lift of each binary antidiagonal contraction has height
at most log r when nonzero. Each substitution of the sparse relation
adds at most log(1+4), by the triangle inequality. After two substitutions
every coordinate is ≤ 300 * 5² = 7500. Radix 8192 suffices. A single
mask computes the full projection mod 2.

The candidate list uses the Cunningham Project, Table 2− (November 2026).
All required equalities, primality and period tests are proved here.
No irreducibility assumption on the polynomial is needed.
-/

namespace BinaryOrbit

open Finset Polynomial OMA.S_oeis_a138004 OMA.R_oeis_a138004_R1

/-
The modular exponentiation and Lucas–Pratt lemmas are adapted from the
Apache-2.0 Left to Solve proof of `oeis-a138004.R1.H2.R1.H1` in
`proofs/oeis-a138004.R1.H2.R1.H1.lean`.
The certified target primes are the entries in Cunningham Table 2− used below.
-/

def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | n + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModAux n a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 1 then (sq * (a % m)) % m else sq

def powMod (a e m : ℕ) : ℕ :=
  powModAux 200 a e m

lemma powModAux_eq : ∀ n a e m : ℕ, e < 2 ^ n → powModAux n a e m = a ^ e % m
  | 0, a, e, m, he => by
      have he0 : e = 0 := by simp at he; omega
      subst he0; simp [powModAux]
  | n + 1, a, e, m, he => by
      unfold powModAux
      split_ifs with h0 hodd
      · subst h0; simp
      · have hlt : e / 2 < 2 ^ n := by
          rw [Nat.div_lt_iff_lt_mul (by decide)]
          simpa [pow_succ] using he
        rw [powModAux_eq n a (e / 2) m hlt]
        have heq : e = (e / 2) * 2 + 1 := by omega
        conv_rhs => rw [heq, pow_add, pow_mul, pow_one, sq]
        simp [Nat.mul_mod]
      · have hlt : e / 2 < 2 ^ n := by
          rw [Nat.div_lt_iff_lt_mul (by decide)]
          simpa [pow_succ] using he
        rw [powModAux_eq n a (e / 2) m hlt]
        have heq : e = (e / 2) * 2 := by omega
        conv_rhs => rw [heq, pow_mul, sq]
        simp [Nat.mul_mod]

lemma powMod_eq {a e m : ℕ} (he : e < 2 ^ 200) : powMod a e m = a ^ e % m :=
  powModAux_eq 200 a e m he

lemma lucas_pratt {n a : ℕ} (hn : 2 ≤ n) (hn_lt : n < 2 ^ 200) (hpow : powMod a (n - 1) n = 1)
    (hfac : ∀ q : ℕ, Nat.Prime q → q ∣ n - 1 → powMod a ((n - 1) / q) n ≠ 1) :
    Nat.Prime n := by
  have hnz : NeZero n := ⟨by omega⟩
  have hpow' : a ^ (n - 1) % n = 1 % n := by
    rw [← powMod_eq (by omega), hpow, Nat.mod_eq_of_lt (by omega)]
  have ha_pow : (a : ZMod n) ^ (n - 1) = 1 := by
    have hcast : ((a ^ (n - 1) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hpow'
    simpa using hcast
  have hcop : Nat.Coprime a n := by
    have h1 : Nat.gcd a n ∣ a ^ (n - 1) :=
      dvd_trans (Nat.gcd_dvd_left a n) (dvd_pow_self a (by omega))
    have h2 : Nat.gcd a n ∣ n := Nat.gcd_dvd_right a n
    have h3 : Nat.gcd a n ∣ a ^ (n - 1) % n := (Nat.dvd_mod_iff h2).mpr h1
    rw [hpow', Nat.mod_eq_of_lt (by omega)] at h3
    exact Nat.eq_one_of_dvd_one h3
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime a hcop
  have hu_pow : u ^ (n - 1) = 1 := by
    ext
    simp [u, ha_pow]
  have hord_dvd : orderOf u ∣ n - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hord_eq : orderOf u = n - 1 := by
    by_contra hne
    have hlt : orderOf u < n - 1 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hord_dvd) hne
    rcases hord_dvd with ⟨k, hk⟩
    have hk2 : 2 ≤ k := by
      have hpos : 0 < orderOf u := orderOf_pos_iff.mpr (isOfFinOrder_of_finite u)
      nlinarith
    obtain ⟨q, hq_prime, hq_dvd_k⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    have hq_dvd : q ∣ n - 1 := dvd_trans hq_dvd_k ⟨orderOf u, by linarith⟩
    rcases hq_dvd_k with ⟨t, rfl⟩
    have hdiv : (n - 1) / q = orderOf u * t := by
      rw [hk, show orderOf u * (q * t) = q * (orderOf u * t) by ring]
      exact Nat.mul_div_right _ hq_prime.pos
    have hu_div : u ^ ((n - 1) / q) = 1 := by
      rw [hdiv, pow_mul, pow_orderOf_eq_one, one_pow]
    have ha_div : (a : ZMod n) ^ ((n - 1) / q) = 1 := by
      have := congrArg Units.val hu_div
      simpa [u] using this
    have hmod : a ^ ((n - 1) / q) % n = 1 % n := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa using ha_div
    have hdiv_lt : (n - 1) / q < 2 ^ 200 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    rw [Nat.mod_eq_of_lt (show 1 < n by omega), ← powMod_eq hdiv_lt] at hmod
    exact hfac q hq_prime hq_dvd hmod
  have htot_ge : n - 1 ≤ Nat.totient n := by
    rw [← hord_eq]
    have h1 : orderOf u ∣ Fintype.card (ZMod n)ˣ := orderOf_dvd_card
    rw [ZMod.card_units_eq_totient] at h1
    exact Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) h1
  have htot_le : Nat.totient n ≤ n - 1 := by
    have hlt : Nat.totient n < n := Nat.totient_lt n (by omega)
    omega
  exact (Nat.totient_eq_iff_prime (by omega)).mp (le_antisymm htot_le htot_ge)

private lemma prime_mem_factor_list {p : ℕ} (hp : Nat.Prime p) :
    ∀ factors : List ℕ, (∀ q ∈ factors, Nat.Prime q) → p ∣ factors.prod → p ∈ factors
  | [], _, h => (hp.not_dvd_one (by simpa using h)).elim
  | q :: factors, hpr, h => by
      rw [List.prod_cons] at h
      rcases hp.dvd_mul.mp h with hq | hfactors
      · have hq_prime := hpr q (by simp)
        exact List.mem_cons.mpr (.inl ((hq_prime.eq_one_or_self_of_dvd p hq).resolve_left hp.ne_one))
      · exact List.mem_cons.mpr (.inr (prime_mem_factor_list hp factors
          (fun r hr => hpr r (List.mem_cons.mpr (.inr hr))) hfactors))

private lemma lucas_pratt_factor_list {n a : ℕ} (factors : List ℕ)
    (hn : 2 ≤ n) (hn_lt : n < 2 ^ 200) (hpow : powMod a (n - 1) n = 1)
    (hprod : factors.prod = n - 1)
    (hcheck : factors.all (fun q => decide (powMod a ((n - 1) / q) n ≠ 1)) = true)
    (hpr : ∀ q ∈ factors, Nat.Prime q) : Nat.Prime n := by
  apply lucas_pratt hn hn_lt hpow
  intro q hq hqdvd
  rw [← hprod] at hqdvd
  exact of_decide_eq_true (List.all_eq_true.mp hcheck q
    (prime_mem_factor_list hq factors hpr hqdvd))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_1049 : Nat.Prime 1049 := by
  apply lucas_pratt_factor_list (a := 3) [2, 2, 2, 131]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_1061 : Nat.Prime 1061 := by
  apply lucas_pratt_factor_list (a := 2) [2, 2, 5, 53]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_1103 : Nat.Prime 1103 := by
  apply lucas_pratt_factor_list (a := 5) [2, 19, 29]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_1123 : Nat.Prime 1123 := by
  apply lucas_pratt_factor_list (a := 2) [2, 3, 11, 17]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_1321 : Nat.Prime 1321 := by
  apply lucas_pratt_factor_list (a := 13) [2, 2, 2, 3, 5, 11]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_1409 : Nat.Prime 1409 := by
  apply lucas_pratt_factor_list (a := 3) [2, 2, 2, 2, 2, 2, 2, 11]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_1433 : Nat.Prime 1433 := by
  apply lucas_pratt_factor_list (a := 3) [2, 2, 2, 179]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_1531 : Nat.Prime 1531 := by
  apply lucas_pratt_factor_list (a := 2) [2, 3, 3, 5, 17]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_1753 : Nat.Prime 1753 := by
  apply lucas_pratt_factor_list (a := 7) [2, 2, 2, 3, 73]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_1867 : Nat.Prime 1867 := by
  apply lucas_pratt_factor_list (a := 2) [2, 3, 311]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_1871 : Nat.Prime 1871 := by
  apply lucas_pratt_factor_list (a := 14) [2, 5, 11, 17]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_1889 : Nat.Prime 1889 := by
  apply lucas_pratt_factor_list (a := 3) [2, 2, 2, 2, 2, 59]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_1901 : Nat.Prime 1901 := by
  apply lucas_pratt_factor_list (a := 2) [2, 2, 5, 5, 19]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_1913 : Nat.Prime 1913 := by
  apply lucas_pratt_factor_list (a := 3) [2, 2, 2, 239]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_2207 : Nat.Prime 2207 := by
  apply lucas_pratt_factor_list (a := 5) [2, 1103]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · decide
  · exact prime_1103

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_2411 : Nat.Prime 2411 := by
  apply lucas_pratt_factor_list (a := 6) [2, 5, 241]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_2503 : Nat.Prime 2503 := by
  apply lucas_pratt_factor_list (a := 3) [2, 3, 3, 139]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_2551 : Nat.Prime 2551 := by
  apply lucas_pratt_factor_list (a := 6) [2, 3, 5, 5, 17]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_2713 : Nat.Prime 2713 := by
  apply lucas_pratt_factor_list (a := 5) [2, 2, 2, 3, 113]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_2819 : Nat.Prime 2819 := by
  apply lucas_pratt_factor_list (a := 2) [2, 1409]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · decide
  · exact prime_1409

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_2953 : Nat.Prime 2953 := by
  apply lucas_pratt_factor_list (a := 13) [2, 2, 2, 3, 3, 41]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_3323 : Nat.Prime 3323 := by
  apply lucas_pratt_factor_list (a := 2) [2, 11, 151]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_3779 : Nat.Prime 3779 := by
  apply lucas_pratt_factor_list (a := 2) [2, 1889]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · decide
  · exact prime_1889

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_4327 : Nat.Prime 4327 := by
  apply lucas_pratt_factor_list (a := 3) [2, 3, 7, 103]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_5639 : Nat.Prime 5639 := by
  apply lucas_pratt_factor_list (a := 7) [2, 2819]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · decide
  · exact prime_2819

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_5737 : Nat.Prime 5737 := by
  apply lucas_pratt_factor_list (a := 5) [2, 2, 2, 3, 239]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_5881 : Nat.Prime 5881 := by
  apply lucas_pratt_factor_list (a := 31) [2, 2, 2, 3, 5, 7, 7]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_6367 : Nat.Prime 6367 := by
  apply lucas_pratt_factor_list (a := 3) [2, 3, 1061]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide
  · decide
  · exact prime_1061

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_7013 : Nat.Prime 7013 := by
  apply lucas_pratt_factor_list (a := 2) [2, 2, 1753]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide
  · decide
  · exact prime_1753

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_7297 : Nat.Prime 7297 := by
  apply lucas_pratt_factor_list (a := 5) [2, 2, 2, 2, 2, 2, 2, 3, 19]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_7559 : Nat.Prime 7559 := by
  apply lucas_pratt_factor_list (a := 13) [2, 3779]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · decide
  · exact prime_3779

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_9719 : Nat.Prime 9719 := by
  apply lucas_pratt_factor_list (a := 17) [2, 43, 113]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_9901 : Nat.Prime 9901 := by
  apply lucas_pratt_factor_list (a := 2) [2, 2, 3, 3, 5, 5, 11]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_11467 : Nat.Prime 11467 := by
  apply lucas_pratt_factor_list (a := 5) [2, 3, 3, 7, 7, 13]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_11471 : Nat.Prime 11471 := by
  apply lucas_pratt_factor_list (a := 11) [2, 5, 31, 37]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_11813 : Nat.Prime 11813 := by
  apply lucas_pratt_factor_list (a := 2) [2, 2, 2953]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide
  · decide
  · exact prime_2953

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_12479 : Nat.Prime 12479 := by
  apply lucas_pratt_factor_list (a := 23) [2, 17, 367]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_13367 : Nat.Prime 13367 := by
  apply lucas_pratt_factor_list (a := 5) [2, 41, 163]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_18617 : Nat.Prime 18617 := by
  apply lucas_pratt_factor_list (a := 3) [2, 2, 2, 13, 179]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_19273 : Nat.Prime 19273 := by
  apply lucas_pratt_factor_list (a := 5) [2, 2, 2, 3, 11, 73]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_20011 : Nat.Prime 20011 := by
  apply lucas_pratt_factor_list (a := 12) [2, 3, 5, 23, 29]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_22453 : Nat.Prime 22453 := by
  apply lucas_pratt_factor_list (a := 5) [2, 2, 3, 1871]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_1871

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_23627 : Nat.Prime 23627 := by
  apply lucas_pratt_factor_list (a := 2) [2, 11813]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · decide
  · exact prime_11813

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_36643 : Nat.Prime 36643 := by
  apply lucas_pratt_factor_list (a := 3) [2, 3, 31, 197]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_39443 : Nat.Prime 39443 := by
  apply lucas_pratt_factor_list (a := 2) [2, 13, 37, 41]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_40429 : Nat.Prime 40429 := by
  apply lucas_pratt_factor_list (a := 14) [2, 2, 3, 3, 1123]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · exact prime_1123

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_41051 : Nat.Prime 41051 := by
  apply lucas_pratt_factor_list (a := 2) [2, 5, 5, 821]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_43399 : Nat.Prime 43399 := by
  apply lucas_pratt_factor_list (a := 13) [2, 3, 3, 2411]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_2411

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_54217 : Nat.Prime 54217 := by
  apply lucas_pratt_factor_list (a := 5) [2, 2, 2, 3, 3, 3, 251]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_55633 : Nat.Prime 55633 := by
  apply lucas_pratt_factor_list (a := 5) [2, 2, 2, 2, 3, 19, 61]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_60661 : Nat.Prime 60661 := by
  apply lucas_pratt_factor_list (a := 2) [2, 2, 3, 3, 5, 337]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_67213 : Nat.Prime 67213 := by
  apply lucas_pratt_factor_list (a := 2) [2, 2, 3, 3, 1867]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · exact prime_1867

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_73471 : Nat.Prime 73471 := by
  apply lucas_pratt_factor_list (a := 3) [2, 3, 5, 31, 79]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_75979 : Nat.Prime 75979 := by
  apply lucas_pratt_factor_list (a := 2) [2, 3, 3, 3, 3, 7, 67]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_123517 : Nat.Prime 123517 := by
  apply lucas_pratt_factor_list (a := 2) [2, 2, 3, 3, 47, 73]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_127973 : Nat.Prime 127973 := by
  apply lucas_pratt_factor_list (a := 2) [2, 2, 13, 23, 107]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_143261 : Nat.Prime 143261 := by
  apply lucas_pratt_factor_list (a := 7) [2, 2, 5, 13, 19, 29]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_176383 : Nat.Prime 176383 := by
  apply lucas_pratt_factor_list (a := 3) [2, 3, 3, 41, 239]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_217823 : Nat.Prime 217823 := by
  apply lucas_pratt_factor_list (a := 5) [2, 11, 9901]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide
  · decide
  · exact prime_9901

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_218083 : Nat.Prime 218083 := by
  apply lucas_pratt_factor_list (a := 2) [2, 3, 19, 1913]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_1913

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_219647 : Nat.Prime 219647 := by
  apply lucas_pratt_factor_list (a := 15) [2, 7, 29, 541]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_235099 : Nat.Prime 235099 := by
  apply lucas_pratt_factor_list (a := 2) [2, 3, 3, 37, 353]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_235241 : Nat.Prime 235241 := by
  apply lucas_pratt_factor_list (a := 3) [2, 2, 2, 5, 5881]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · exact prime_5881

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_236659 : Nat.Prime 236659 := by
  apply lucas_pratt_factor_list (a := 10) [2, 3, 39443]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide
  · decide
  · exact prime_39443

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_382021 : Nat.Prime 382021 := by
  apply lucas_pratt_factor_list (a := 6) [2, 2, 3, 5, 6367]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · exact prime_6367

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_435647 : Nat.Prime 435647 := by
  apply lucas_pratt_factor_list (a := 5) [2, 217823]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · decide
  · exact prime_217823

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_553873 : Nat.Prime 553873 := by
  apply lucas_pratt_factor_list (a := 7) [2, 2, 2, 2, 3, 11, 1049]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_1049

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_582689 : Nat.Prime 582689 := by
  apply lucas_pratt_factor_list (a := 3) [2, 2, 2, 2, 2, 131, 139]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_702773 : Nat.Prime 702773 := by
  apply lucas_pratt_factor_list (a := 2) [2, 2, 7, 19, 1321]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · exact prime_1321

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_1032839 : Nat.Prime 1032839 := by
  apply lucas_pratt_factor_list (a := 11) [2, 23, 22453]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide
  · decide
  · exact prime_22453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_1071379 : Nat.Prime 1071379 := by
  apply lucas_pratt_factor_list (a := 2) [2, 3, 3, 7, 11, 773]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_2099863 : Nat.Prime 2099863 := by
  apply lucas_pratt_factor_list (a := 3) [2, 3, 3, 43, 2713]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · exact prime_2713

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_2298041 : Nat.Prime 2298041 := by
  apply lucas_pratt_factor_list (a := 13) [2, 2, 2, 5, 73, 787]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_2613883 : Nat.Prime 2613883 := by
  apply lucas_pratt_factor_list (a := 5) [2, 3, 435647]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide
  · decide
  · exact prime_435647

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_2678551 : Nat.Prime 2678551 := by
  apply lucas_pratt_factor_list (a := 3) [2, 3, 5, 5, 7, 2551]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_2551

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_2973161 : Nat.Prime 2973161 := by
  apply lucas_pratt_factor_list (a := 15) [2, 2, 2, 5, 239, 311]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_6546961 : Nat.Prime 6546961 := by
  apply lucas_pratt_factor_list (a := 13) [2, 2, 2, 2, 3, 3, 3, 5, 7, 433]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_9071791 : Nat.Prime 9071791 := by
  apply lucas_pratt_factor_list (a := 7) [2, 3, 5, 7, 13, 3323]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_3323

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_9341359 : Nat.Prime 9341359 := by
  apply lucas_pratt_factor_list (a := 3) [2, 3, 13, 23, 41, 127]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_16124599 : Nat.Prime 16124599 := by
  apply lucas_pratt_factor_list (a := 3) [2, 3, 3, 7, 127973]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · exact prime_127973

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_23262667 : Nat.Prime 23262667 := by
  apply lucas_pratt_factor_list (a := 2) [2, 3, 7, 553873]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_553873

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_51397399 : Nat.Prime 51397399 := by
  apply lucas_pratt_factor_list (a := 3) [2, 3, 3, 13, 219647]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · exact prime_219647

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_64095791 : Nat.Prime 64095791 := by
  apply lucas_pratt_factor_list (a := 7) [2, 5, 11, 582689]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_582689

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_78563533 : Nat.Prime 78563533 := by
  apply lucas_pratt_factor_list (a := 2) [2, 2, 3, 6546961]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_6546961

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_105465631 : Nat.Prime 105465631 := by
  apply lucas_pratt_factor_list (a := 3) [2, 3, 5, 263, 13367]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · exact prime_13367

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_134000609 : Nat.Prime 134000609 := by
  apply lucas_pratt_factor_list (a := 11) [2, 2, 2, 2, 2, 7, 239, 2503]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_2503

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_386990377 : Nat.Prime 386990377 := by
  apply lucas_pratt_factor_list (a := 5) [2, 2, 2, 3, 16124599]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · exact prime_16124599

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_489245819 : Nat.Prime 489245819 := by
  apply lucas_pratt_factor_list (a := 2) [2, 59, 101, 41051]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_41051

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_546214519 : Nat.Prime 546214519 := by
  apply lucas_pratt_factor_list (a := 3) [2, 3, 3, 4327, 7013]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_4327
  · exact prime_7013

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_594632201 : Nat.Prime 594632201 := by
  apply lucas_pratt_factor_list (a := 3) [2, 2, 2, 5, 5, 2973161]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_2973161

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_952315817 : Nat.Prime 952315817 := by
  apply lucas_pratt_factor_list (a := 3) [2, 2, 2, 503, 236659]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · exact prime_236659

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_2898300473 : Nat.Prime 2898300473 := by
  apply lucas_pratt_factor_list (a := 3) [2, 2, 2, 23, 67, 235099]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_235099

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_4649919401 : Nat.Prime 4649919401 := by
  apply lucas_pratt_factor_list (a := 3) [2, 2, 2, 5, 5, 7, 19, 31, 5639]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_5639

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_7068569257 : Nat.Prime 7068569257 := by
  apply lucas_pratt_factor_list (a := 5) [2, 2, 2, 3, 3, 7, 97, 191, 757]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_14718679249 : Nat.Prime 14718679249 := by
  apply lucas_pratt_factor_list (a := 17) [2, 2, 2, 2, 3, 7, 13, 23, 239, 613]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_21526816037 : Nat.Prime 21526816037 := by
  apply lucas_pratt_factor_list (a := 2) [2, 2, 11, 489245819]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_489245819

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_39940132241 : Nat.Prime 39940132241 := by
  apply lucas_pratt_factor_list (a := 3) [2, 2, 2, 2, 5, 191, 2613883]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_2613883

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_45046959157 : Nat.Prime 45046959157 := by
  apply lucas_pratt_factor_list (a := 2) [2, 2, 3, 3, 18617, 67213]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · exact prime_18617
  · exact prime_67213

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_51062388877 : Nat.Prime 51062388877 := by
  apply lucas_pratt_factor_list (a := 2) [2, 2, 3, 3, 3, 20011, 23627]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_20011
  · exact prime_23627

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_301852494061 : Nat.Prime 301852494061 := by
  apply lucas_pratt_factor_list (a := 2) [2, 2, 3, 5, 13, 386990377]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_386990377

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_329227890301 : Nat.Prime 329227890301 := by
  apply lucas_pratt_factor_list (a := 2) [2, 2, 3, 3, 5, 5, 19, 23, 73, 11467]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_11467

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_600539646253 : Nat.Prime 600539646253 := by
  apply lucas_pratt_factor_list (a := 6) [2, 2, 3, 7, 7, 13, 78563533]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_78563533

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_708005603749 : Nat.Prime 708005603749 := by
  apply lucas_pratt_factor_list (a := 7) [2, 2, 3, 269, 1531, 143261]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · exact prime_1531
  · exact prime_143261

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_9361973132609 : Nat.Prime 9361973132609 := by
  apply lucas_pratt_factor_list (a := 3) [2, 2, 2, 2, 2, 2, 19, 73, 105465631]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_105465631

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_16753783618801 : Nat.Prime 16753783618801 := by
  apply lucas_pratt_factor_list (a := 7) [2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 5, 19, 9071791]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_9071791

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_18158209813151 : Nat.Prime 18158209813151 := by
  apply lucas_pratt_factor_list (a := 11) [2, 5, 5, 11, 31, 107, 131, 75979]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_75979

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_192971705688577 : Nat.Prime 192971705688577 := by
  apply lucas_pratt_factor_list (a := 10) [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 2207, 702773]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_2207
  · exact prime_702773

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_332584516519201 : Nat.Prime 332584516519201 := by
  apply lucas_pratt_factor_list (a := 13) [2, 2, 2, 2, 2, 3, 3, 5, 5, 11, 23, 131, 191, 7297]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_7297

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_1159540629640123 : Nat.Prime 1159540629640123 := by
  apply lucas_pratt_factor_list (a := 2) [2, 3, 587, 329227890301]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_329227890301

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_7181151156516637 : Nat.Prime 7181151156516637 := by
  apply lucas_pratt_factor_list (a := 2) [2, 2, 3, 3, 3, 13, 199, 401, 64095791]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_64095791

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_23505087377168227 : Nat.Prime 23505087377168227 := by
  apply lucas_pratt_factor_list (a := 2) [2, 3, 3, 60661, 21526816037]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_60661
  · exact prime_21526816037

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_27240797141421041 : Nat.Prime 27240797141421041 := by
  apply lucas_pratt_factor_list (a := 3) [2, 2, 2, 2, 5, 7559, 45046959157]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_7559
  · exact prime_45046959157

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_67035835028187281 : Nat.Prime 67035835028187281 := by
  apply lucas_pratt_factor_list (a := 3) [2, 2, 2, 2, 5, 131, 2207, 2898300473]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_2207
  · exact prime_2898300473

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_86022680855503501 : Nat.Prime 86022680855503501 := by
  apply lucas_pratt_factor_list (a := 2) [2, 2, 3, 3, 3, 3, 3, 5, 5, 5, 708005603749]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_708005603749

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_3712990163251158343 : Nat.Prime 3712990163251158343 := by
  apply lucas_pratt_factor_list (a := 5) [2, 3, 3, 3, 3, 3, 3, 7, 382021, 952315817]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_382021
  · exact prime_952315817

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_13444476836590589479 : Nat.Prime 13444476836590589479 := by
  apply lucas_pratt_factor_list (a := 7) [2, 3, 13, 23, 12479, 600539646253]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · exact prime_12479
  · exact prime_600539646253

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_51441563151591093599 : Nat.Prime 51441563151591093599 := by
  apply lucas_pratt_factor_list (a := 17) [2, 13, 23, 86022680855503501]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_86022680855503501

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_54645039065690608247 : Nat.Prime 54645039065690608247 := by
  apply lucas_pratt_factor_list (a := 5) [2, 17, 59, 27240797141421041]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_27240797141421041

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_87274497124602996457 : Nat.Prime 87274497124602996457 := by
  apply lucas_pratt_factor_list (a := 5) [2, 2, 2, 3, 31, 191, 1032839, 594632201]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_1032839
  · exact prime_594632201

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_178230287214063289511 : Nat.Prime 178230287214063289511 := by
  apply lucas_pratt_factor_list (a := 11) [2, 5, 251, 235241, 301852494061]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_235241
  · exact prime_301852494061

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_200371782507468343957 : Nat.Prime 200371782507468343957 := by
  apply lucas_pratt_factor_list (a := 2) [2, 2, 3, 3, 40429, 2678551, 51397399]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · exact prime_40429
  · exact prime_2678551
  · exact prime_51397399

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_231809917527471617699 : Nat.Prime 231809917527471617699 := by
  apply lucas_pratt_factor_list (a := 2) [2, 7, 13, 19, 67035835028187281]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · exact prime_67035835028187281

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_260242449712509916159 : Nat.Prime 260242449712509916159 := by
  apply lucas_pratt_factor_list (a := 6) [2, 3, 13, 23, 23, 123517, 51062388877]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_123517
  · exact prime_51062388877

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_463619835054943235399 : Nat.Prime 463619835054943235399 := by
  apply lucas_pratt_factor_list (a := 11) [2, 231809917527471617699]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · decide
  · exact prime_231809917527471617699

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_8345157030988978237183 : Nat.Prime 8345157030988978237183 := by
  apply lucas_pratt_factor_list (a := 3) [2, 3, 3, 463619835054943235399]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_463619835054943235399

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_61676882198695257501367 : Nat.Prime 61676882198695257501367 := by
  apply lucas_pratt_factor_list (a := 5) [2, 3, 3, 251, 1901, 7181151156516637]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · exact prime_1901
  · exact prime_7181151156516637

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_12070396178249893039969681 : Nat.Prime 12070396178249893039969681 := by
  apply lucas_pratt_factor_list (a := 13) [2, 2, 2, 2, 3, 5, 251, 200371782507468343957]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_200371782507468343957

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_10251340779834444700957776169 : Nat.Prime 10251340779834444700957776169 := by
  apply lucas_pratt_factor_list (a := 7) [2, 2, 2, 3, 103, 809, 218083, 23505087377168227]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_218083
  · exact prime_23505087377168227

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_37201708625305146303973352041 : Nat.Prime 37201708625305146303973352041 := by
  apply lucas_pratt_factor_list (a := 19) [2, 2, 2, 3, 3, 5, 7, 29, 61, 8345157030988978237183]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_8345157030988978237183

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_4982397651178256151338302204762057 : Nat.Prime 4982397651178256151338302204762057 := by
  apply lucas_pratt_factor_list (a := 5) [2, 2, 2, 3, 7, 11, 263, 10251340779834444700957776169]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_10251340779834444700957776169

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_161135893658601063335775999629882191 : Nat.Prime 161135893658601063335775999629882191 := by
  apply lucas_pratt_factor_list (a := 3) [2, 3, 5, 7, 59, 337, 19273, 36643, 54645039065690608247]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_19273
  · exact prime_36643
  · exact prime_54645039065690608247

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_1489459109360039866456940197095433721664951999121 : Nat.Prime 1489459109360039866456940197095433721664951999121 := by
  apply lucas_pratt_factor_list (a := 19) [2, 2, 2, 2, 3, 5, 7, 41, 163, 179, 643, 919, 43399, 1071379, 23262667, 1159540629640123]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_43399
  · exact prime_1071379
  · exact prime_23262667
  · exact prime_1159540629640123

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma prime_7110008717824458123105014279253754096863768062879 : Nat.Prime 7110008717824458123105014279253754096863768062879 := by
  apply lucas_pratt_factor_list (a := 7) [2, 13, 13, 239, 546214519, 161135893658601063335775999629882191]
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · exact prime_546214519
  · exact prime_161135893658601063335775999629882191

/- The bounded order classification follows the preceding range in
`proofs/oeis-a138004.R1.H2.R1.H1.lean` from open-math-agents (Apache-2.0). -/
private def ordersPairs : List (ℕ × ℕ) :=
  [(311, 155), (337, 21), (359, 179), (367, 183), (383, 191), (431, 43),
    (439, 73), (463, 231), (479, 239), (487, 243), (503, 251), (599, 299)]

private def ordersWitness (p : ℕ) : ℕ :=
  ((ordersPairs.find? fun pair => pair.1 == p).map Prod.snd).getD (p - 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma ordersTable :
    ∀ i : Fin 300, let p := i.val + 301
      let s := ordersWitness p
      p.Prime → p % 2 = 1 → 0 < s ∧ s < 600 ∧ 2 ^ s % p = 1 ∧
        ∀ t : Fin 600, 0 < t.val → t.val % 2 = 1 → t.val ∣ s →
          2 ^ t.val % p = 1 → (p, t.val) ∈ ordersPairs := by
  decide +kernel

lemma pinPR {p r : ℕ} (hlo : 300 < p) (hle : p ≤ 600) (hp : p.Prime)
    (hpo : Odd p) (hro : Odd r) (hr : 0 < r) (hd : p ∣ 2 ^ r - 1)
    (hmin : ∀ t, 0 < t → t < r → ¬ p ∣ 2 ^ t - 1) :
    (p = 311 ∧ r = 155) ∨ (p = 337 ∧ r = 21) ∨ (p = 359 ∧ r = 179) ∨
    (p = 367 ∧ r = 183) ∨ (p = 383 ∧ r = 191) ∨ (p = 431 ∧ r = 43) ∨
    (p = 439 ∧ r = 73) ∨ (p = 463 ∧ r = 231) ∨ (p = 479 ∧ r = 239) ∨
    (p = 487 ∧ r = 243) ∨ (p = 503 ∧ r = 251) ∨ (p = 599 ∧ r = 299) := by
  let i : Fin 300 := ⟨p - 301, by omega⟩
  have hi : i.val + 301 = p := by dsimp [i]; omega
  have htable := ordersTable i
  dsimp only at htable
  rw [hi] at htable
  obtain ⟨hspos, hslt, hspow, hcheck⟩ := htable hp (Nat.odd_iff.mp hpo)
  let s := ordersWitness p
  have hdvd (t : ℕ) : p ∣ 2 ^ t - 1 ↔ 2 ^ t ≡ 1 [MOD p] := by
    rw [← Nat.modEq_iff_dvd' (Nat.succ_le_of_lt (by positivity : 0 < (2 : ℕ) ^ t))]
    exact ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩
  have hone : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  have hrmod := (hdvd r).mp hd
  have hsmod : 2 ^ s ≡ 1 [MOD p] := by simpa only [Nat.ModEq, hone] using hspow
  have hrs : r ∣ s := by
    have hrem : 2 ^ (s % r) ≡ 2 ^ s [MOD p] := calc
      2 ^ (s % r) ≡ 2 ^ (s % r) * (2 ^ r) ^ (s / r) [MOD p] := by
        simpa only [one_pow, mul_one] using
          (Nat.ModEq.refl (2 ^ (s % r))).mul (hrmod.symm.pow (s / r))
      _ ≡ 2 ^ s [MOD p] := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    apply Nat.dvd_of_mod_eq_zero
    by_contra hne
    exact hmin (s % r) (Nat.pos_of_ne_zero hne) (Nat.mod_lt _ hr)
      ((hdvd _).mpr (hrem.trans hsmod))
  let t : Fin 600 := ⟨r, (Nat.le_of_dvd hspos hrs).trans_lt hslt⟩
  have hrres : 2 ^ r % p = 1 := by simpa only [Nat.ModEq, hone] using hrmod
  have hlisted : (p, r) ∈ ordersPairs := hcheck t hr (Nat.odd_iff.mp hro) hrs hrres
  simpa [ordersPairs] using hlisted

def B : ℕ := 8192

lemma B_pos : 0 < B := by decide
lemma B_gt_one : 1 < B := by decide

def digit (x k : ℕ) : ℕ := (x / B ^ k) % B

def coeff (x k : ℕ) : ZMod 2 := ((digit x k : ℕ) : ZMod 2)

def mod2Digits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => (x % 2) + B * mod2Digits n (x / B)

private lemma mask_as_sum (n : ℕ) :
    (B ^ n - 1) / (B - 1) = ∑ i ∈ Finset.range n, B ^ i := by
  rw [← geom_sum_mul_of_one_le B_gt_one.le n, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt B_gt_one)]

private lemma mask_split (x y : ℕ) :
    x &&& (1 + B * y) = x % 2 + B * ((x / B) &&& y) := by
  have hmod : (x &&& (1 + B * y)) % B = x % 2 := by
    have hm : ∀ a b : ℕ, (a &&& b) % B = (a % B) &&& (b % B) :=
      fun _ _ => Nat.and_mod_two_pow (n := 13)
    rw [hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt B_gt_one, Nat.and_one_is_mod,
      Nat.mod_mod_of_dvd x (by decide : 2 ∣ B)]
  have hdiv : (x &&& (1 + B * y)) / B = (x / B) &&& y := by
    have hd : ∀ a b : ℕ, (a &&& b) / B = (a / B) &&& (b / B) :=
      fun _ _ => Nat.and_div_two_pow (n := 13)
    rw [hd, Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt B_gt_one, zero_add]
  exact (Nat.mod_add_div (x &&& (1 + B * y)) B).symm.trans (by rw [hmod, hdiv])

lemma mod2Digits_mask (n x : ℕ) : mod2Digits n x = x &&& ((B ^ n - 1) / (B - 1)) := by
  rw [mask_as_sum]
  induction n generalizing x with
  | zero => simp [mod2Digits]
  | succ n ih =>
    rw [mod2Digits, geom_sum_succ, add_comm (B * _), mask_split, ih]


def checkBin : ℕ → ℕ → Bool
  | 0, x => x == 0
  | n + 1, x => (x % B ≤ 1) && checkBin n (x / B)

def sumDigits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => x % B + sumDigits n (x / B)

private def kMulRaw (r Br G a b : ℕ) : ℕ :=
  let p := a * b
  let p1 := (p % Br) + (p / Br) * G
  let p2 := (p1 % Br) + (p1 / Br) * G
  mod2Digits r p2

def kMul (_r Br G a b : ℕ) : ℕ :=
  let p := a * b
  let p1 := (p % Br) + (p / Br) * G
  let p2 := (p1 % Br) + (p1 / Br) * G
  p2 &&& ((Br - 1) / (B - 1))

private lemma kMul_eq (r G a b : ℕ) : kMul r (B^r) G a b = kMulRaw r (B^r) G a b := by
  simp only [kMul, kMulRaw, mod2Digits_mask]

def kPowAux (r Br G : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | n + 1, base, e, acc =>
    if e = 0 then acc
    else
      let acc' := if e % 2 = 1 then kMul r Br G acc base else acc
      kPowAux r Br G n (kMul r Br G base base) (e / 2) acc'

def kPow (r Br G a e : ℕ) : ℕ :=
  kPowAux r Br G 300 a e 1

noncomputable def toPolyN (n x : ℕ) : Polynomial (ZMod 2) :=
  ∑ k ∈ Finset.range n, Polynomial.C (coeff x k) * Polynomial.X ^ k

lemma digit_zero_eq (x : ℕ) : digit x 0 = x % B := by
  simp [digit]

lemma digit_succ_eq (x k : ℕ) : digit x (k + 1) = digit (x / B) k := by
  simp [digit, pow_succ', Nat.div_div_eq_div_mul]

lemma digit_eq_zero_of_lt {n x k : ℕ} (hx : x < B ^ n) (hk : n ≤ k) : digit x k = 0 := by
  unfold digit
  have hle : B ^ n ≤ B ^ k := Nat.pow_le_pow_right B_pos hk
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle), Nat.zero_mod]

lemma digit_lt_B (x k : ℕ) : digit x k < B :=
  Nat.mod_lt _ B_pos

lemma nat_eq_sum_digits : ∀ n x : ℕ, x < B ^ n →
    x = ∑ k ∈ Finset.range n, digit x k * B ^ k
  | 0, x, hx => by
      simp at hx
      simp [hx]
  | n + 1, x, hx => by
      have hdiv_lt : x / B < B ^ n := by
        rw [Nat.div_lt_iff_lt_mul B_pos]
        simpa [pow_succ] using hx
      have ih := nat_eq_sum_digits n (x / B) hdiv_lt
      rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one, digit_zero_eq, digit_succ_eq]
      have hpow : ∀ k, digit (x / B) k * B ^ (k + 1) = B * (digit (x / B) k * B ^ k) := by
        intro k; rw [pow_succ']; ring
      simp_rw [hpow, ← Finset.mul_sum, ← ih]
      linarith [Nat.div_add_mod x B]

lemma digit_sum_eq : ∀ n (f : ℕ → ℕ), (∀ k < n, f k < B) →
    (∑ k ∈ Finset.range n, f k * B ^ k) < B ^ n ∧
    ∀ k < n, digit (∑ j ∈ Finset.range n, f j * B ^ j) k = f k
  | 0, f, _ => by simp
  | n + 1, f, hf => by
      have hsub := digit_sum_eq n (fun k => f (k + 1)) (fun k hk => hf (k + 1) (by omega))
      have hsum : ∑ j ∈ Finset.range (n + 1), f j * B ^ j =
          f 0 + B * ∑ j ∈ Finset.range n, f (j + 1) * B ^ j := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, mul_one, add_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ']; ring
      rw [hsum]
      have hf0 : f 0 < B := hf 0 (by omega)
      refine ⟨?_, ?_⟩
      · have h1 := hsub.1
        rw [pow_succ']
        nlinarith
      · intro k hk
        cases k with
        | zero =>
          rw [digit_zero_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf0]
        | succ k =>
          rw [digit_succ_eq]
          have hdiv : (f 0 + B * ∑ j ∈ Finset.range n, f (j + 1) * B ^ j) / B =
              ∑ j ∈ Finset.range n, f (j + 1) * B ^ j := by
            rw [Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt hf0, zero_add]
          rw [hdiv]
          exact hsub.2 k (by omega)

lemma checkBin_spec : ∀ n x : ℕ, checkBin n x = true →
    x < B ^ n ∧ ∀ k, digit x k ≤ 1
  | 0, x, h => by
      simp [checkBin] at h
      subst h
      exact ⟨by simp, fun k => by simp [digit]⟩
  | n + 1, x, h => by
      simp only [checkBin, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨h0, hrest⟩
      rcases checkBin_spec n (x / B) hrest with ⟨hlt, hdig⟩
      refine ⟨?_, ?_⟩
      · rw [pow_succ']
        have hdm := Nat.div_add_mod x B
        have hmod : x % B < B := Nat.mod_lt x B_pos
        nlinarith
      · intro k
        cases k with
        | zero => simpa [digit_zero_eq] using h0
        | succ k => rw [digit_succ_eq]; exact hdig k

lemma sumDigits_eq : ∀ n x : ℕ,
    sumDigits n x = ∑ k ∈ Finset.range n, digit x k
  | 0, _ => by simp [sumDigits]
  | n + 1, x => by
      rw [sumDigits, Finset.sum_range_succ', digit_zero_eq, sumDigits_eq n (x / B)]
      simp only [digit_succ_eq]
      omega

lemma mod2Digits_spec : ∀ n x : ℕ,
    mod2Digits n x < B ^ n ∧
    ∀ k, digit (mod2Digits n x) k = if k < n then digit x k % 2 else 0
  | 0, x => by
      simp [mod2Digits, digit]
  | n + 1, x => by
      rcases mod2Digits_spec n (x / B) with ⟨hlt, hdig⟩
      have hmod2 : x % 2 < B := lt_of_lt_of_le (Nat.mod_lt x (by decide)) (by decide)
      refine ⟨?_, ?_⟩
      · rw [mod2Digits, pow_succ']
        nlinarith
      · intro k
        cases k with
        | zero =>
          simp only [mod2Digits, digit_zero_eq, Nat.zero_lt_succ, ↓reduceIte]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmod2]
          have h2B : 2 ∣ B := by decide
          exact (Nat.mod_mod_of_dvd x h2B).symm
        | succ k =>
          rw [mod2Digits, digit_succ_eq]
          have hdiv : (x % 2 + B * mod2Digits n (x / B)) / B = mod2Digits n (x / B) := by
            rw [Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt hmod2, zero_add]
          rw [hdiv, hdig k]
          simp [digit_succ_eq]

lemma coeff_eq_mod2 (x k : ℕ) : coeff x k = (((digit x k % 2 : ℕ) : ZMod 2)) := by
  unfold coeff
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by simp [Nat.ModEq])

lemma coeff_mod2Digits {n x k : ℕ} (hk : k < n) :
    coeff (mod2Digits n x) k = coeff x k := by
  rw [coeff_eq_mod2, (mod2Digits_spec n x).2 k, if_pos hk, Nat.mod_mod, ← coeff_eq_mod2]

lemma toPolyN_mod2Digits (n x : ℕ) : toPolyN n (mod2Digits n x) = toPolyN n x := by
  unfold toPolyN
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [coeff_mod2Digits (Finset.mem_range.mp hk)]

lemma toPolyN_coeff (n x k : ℕ) :
    (toPolyN n x).coeff k = if k < n then coeff x k else 0 := by
  unfold toPolyN
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  · refine Finset.sum_eq_zero fun j hj => ?_
    have hne : k ≠ j := by
      have := Finset.mem_range.mp hj
      omega
    simp [hne]

lemma toPolyN_eq_of_lt {n m x : ℕ} (hnm : n ≤ m) (hx : x < B ^ n) :
    toPolyN m x = toPolyN n x := by
  ext k
  rw [toPolyN_coeff, toPolyN_coeff]
  split_ifs with h1 h2
  · rfl
  · have h0 : digit x k = 0 := digit_eq_zero_of_lt hx (by omega)
    simp [coeff, h0]
  · omega
  · rfl

lemma toPolyN_one {n : ℕ} (hn : 0 < n) : toPolyN n 1 = 1 := by
  ext k
  rw [toPolyN_coeff, Polynomial.coeff_one]
  cases k with
  | zero =>
    simp [hn, coeff, digit, B]
  | succ k =>
    have h0 : digit 1 (k + 1) = 0 := by
      apply digit_eq_zero_of_lt (n := 1) (by decide) (by omega)
    simp [coeff, h0]

lemma digit_mod_Bpow (p r k : ℕ) :
    digit (p % B ^ r) k = if k < r then digit p k else 0 := by
  split_ifs with hk
  · unfold digit
    have hB : B ^ r = B ^ (r - k) * B ^ k := by rw [← pow_add, Nat.sub_add_cancel (le_of_lt hk)]
    have hdvd : B ∣ B ^ (r - k) := by
      cases h : r - k with
      | zero => omega
      | succ t => rw [pow_succ']; exact dvd_mul_right B _
    have h1 : p % B ^ r / B ^ k = (p / B ^ k) % B ^ (r - k) := by
      conv_lhs => rw [hB]
      rw [Nat.mod_mul_left_div_self]
    rw [h1, Nat.mod_mod_of_dvd _ hdvd]
  · exact digit_eq_zero_of_lt (Nat.mod_lt p (pow_pos B_pos r)) (by omega)

lemma digit_div_Bpow (p r k : ℕ) :
    digit (p / B ^ r) k = digit p (k + r) := by
  unfold digit
  rw [Nat.div_div_eq_div_mul, ← pow_add, add_comm]

lemma toPolyN_split {r n p : ℕ} (hr : r ≤ n) :
    toPolyN n p = toPolyN r (p % B ^ r) + Polynomial.X ^ r * toPolyN (n - r) (p / B ^ r) := by
  ext k
  rw [Polynomial.coeff_add, toPolyN_coeff, toPolyN_coeff, Polynomial.coeff_X_pow_mul']
  by_cases hkr : k < r
  · rw [if_pos (lt_of_lt_of_le hkr hr), if_pos hkr, if_neg (show ¬ r ≤ k by omega), add_zero]
    have hdig := digit_mod_Bpow p r k
    rw [if_pos hkr] at hdig
    simp [coeff, hdig]
  · rw [if_neg hkr, if_pos (show r ≤ k by omega), zero_add, toPolyN_coeff]
    by_cases hkn : k < n
    · rw [if_pos hkn, if_pos (show k - r < n - r by omega)]
      have hdig := digit_div_Bpow p r (k - r)
      rw [Nat.sub_add_cancel (by omega)] at hdig
      simp [coeff, hdig]
    · rw [if_neg hkn, if_neg (show ¬ k - r < n - r by omega)]

lemma carryfree_add {n x y : ℕ} (hx : x < B ^ n) (hy : y < B ^ n)
    (hbound : ∀ k < n, digit x k + digit y k < B) :
    x + y < B ^ n ∧
    (∀ k < n, digit (x + y) k = digit x k + digit y k) ∧
    toPolyN n (x + y) = toPolyN n x + toPolyN n y := by
  have hsum : x + y = ∑ k ∈ Finset.range n, (digit x k + digit y k) * B ^ k := by
    conv_lhs => rw [nat_eq_sum_digits n x hx, nat_eq_sum_digits n y hy]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hds := digit_sum_eq n (fun k => digit x k + digit y k) hbound
  rw [← hsum] at hds
  refine ⟨hds.1, hds.2, ?_⟩
  ext k
  rw [Polynomial.coeff_add, toPolyN_coeff, toPolyN_coeff, toPolyN_coeff]
  split_ifs with hk
  · simp [coeff, hds.2 k hk]
  · simp

lemma carryfree_mul {n m x y : ℕ} (hx : x < B ^ n) (hy : y < B ^ m)
    (hbound : ∀ k < n + m, (∑ i ∈ Finset.range (k + 1), digit x i * digit y (k - i)) < B) :
    x * y < B ^ (n + m) ∧
    (∀ k < n + m, digit (x * y) k = ∑ i ∈ Finset.range (k + 1), digit x i * digit y (k - i)) ∧
    toPolyN (n + m) (x * y) = toPolyN n x * toPolyN m y := by
  have hsum : x * y =
      ∑ k ∈ Finset.range (n + m),
        (∑ i ∈ Finset.range (k + 1), digit x i * digit y (k - i)) * B ^ k := by
    conv_lhs => rw [nat_eq_sum_digits n x hx, nat_eq_sum_digits m y hy]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hzero : ∀ i j, ¬ (i < n ∧ j < m) → digit x i * digit y j = 0 := by
      intro i j hnot
      by_cases hi : i < n
      · have hj : m ≤ j := by omega
        rw [digit_eq_zero_of_lt hy hj, mul_zero]
      · rw [digit_eq_zero_of_lt hx (by omega), zero_mul]
    calc
      ∑ p ∈ Finset.range n ×ˢ Finset.range m, (digit x p.1 * B ^ p.1) * (digit y p.2 * B ^ p.2)
          = ∑ p ∈ Finset.range n ×ˢ Finset.range m, (digit x p.1 * digit y p.2) * B ^ (p.1 + p.2) := by
              refine Finset.sum_congr rfl fun p _ => by rw [pow_add]; ring
      _ = ∑ k ∈ Finset.range (n + m),
            ∑ p ∈ (Finset.range n ×ˢ Finset.range m).filter (fun p => p.1 + p.2 = k),
              (digit x p.1 * digit y p.2) * B ^ k := by
              rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)]
              · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p hp => ?_
                rw [(Finset.mem_filter.mp hp).2]
              · intro p hp
                rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
                exact Finset.mem_range.mpr (by linarith [Finset.mem_range.mp h1, Finset.mem_range.mp h2])
      _ = ∑ k ∈ Finset.range (n + m),
            (∑ i ∈ Finset.range (k + 1), digit x i * digit y (k - i)) * B ^ k := by
              refine Finset.sum_congr rfl fun k hk => ?_
              rw [Finset.sum_mul]
              symm
              refine Finset.sum_bij_ne_zero (fun i _ _ => (i, k - i)) ?_ ?_ ?_ ?_
              · intro i hi hne
                have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                have hprod : digit x i * digit y (k - i) ≠ 0 := fun h0 => by simp [h0] at hne
                have hnm : i < n ∧ k - i < m := by
                  by_contra hnot
                  exact hprod (hzero i (k - i) hnot)
                exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                  ⟨Finset.mem_range.mpr hnm.1, Finset.mem_range.mpr hnm.2⟩, by omega⟩
              · intro i1 _ _ i2 _ _ heq
                exact (Prod.mk.inj heq).1
              · intro p hp hne
                rcases Finset.mem_filter.mp hp with ⟨_, hadd⟩
                refine ⟨p.1, Finset.mem_range.mpr (by omega), ?_, ?_⟩
                · simpa [show k - p.1 = p.2 by omega] using hne
                · ext <;> simp; omega
              · intro i hi _
                rfl
  have hds := digit_sum_eq (n + m)
    (fun k => ∑ i ∈ Finset.range (k + 1), digit x i * digit y (k - i)) hbound
  rw [← hsum] at hds
  refine ⟨hds.1, hds.2, ?_⟩
  ext k
  rw [toPolyN_coeff, Polynomial.coeff_mul]
  split_ifs with hk
  · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (toPolyN n x).coeff i * (toPolyN m y).coeff j)]
    simp only [coeff, hds.2 k hk, Nat.cast_sum, Nat.cast_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [toPolyN_coeff, toPolyN_coeff]
    have h1 : (if i < n then coeff x i else 0) = ((digit x i : ℕ) : ZMod 2) := by
      split_ifs with h
      · rfl
      · rw [digit_eq_zero_of_lt hx (by omega)]; simp
    have h2 : (if k - i < m then coeff y (k - i) else 0) = ((digit y (k - i) : ℕ) : ZMod 2) := by
      split_ifs with h
      · rfl
      · rw [digit_eq_zero_of_lt hy (by omega)]; simp
    rw [h1, h2]
  · symm
    refine Finset.sum_eq_zero fun p hp => ?_
    have hadd : p.1 + p.2 = k := by simpa using hp
    rw [toPolyN_coeff, toPolyN_coeff]
    by_cases h1 : p.1 < n
    · rw [if_pos h1, if_neg (by omega), mul_zero]
    · rw [if_neg h1, zero_mul]

lemma sum_digit_reflect_le {d G : ℕ} (hG_lt : G < B ^ d) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), digit G (k - i) ≤ sumDigits d G := by
  have hrefl : ∑ i ∈ Finset.range (k + 1), digit G (k - i) =
      ∑ j ∈ Finset.range (k + 1), digit G j := by
    have h := Finset.sum_range_reflect (digit G) (k + 1)
    simpa [Nat.add_sub_cancel] using h
  rw [hrefl, sumDigits_eq]
  calc
    ∑ j ∈ Finset.range (k + 1), digit G j
        ≤ ∑ j ∈ Finset.range (max (k + 1) d), digit G j :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left _ _))
    _ = ∑ j ∈ Finset.range d, digit G j := by
          symm
          refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun j _ hj => ?_
          exact digit_eq_zero_of_lt hG_lt (by simp at hj; omega)

/-- Each binary contraction has at most r nonzero summands, even near degree 2r. -/
private lemma height_contraction {a b r : ℕ} (ha : a < B ^ r)
    (ha' : ∀ i, digit a i ≤ 1) (hb' : ∀ j, digit b j ≤ 1) (k : ℕ) :
    (∑ i ∈ Finset.range (k+1), digit a i * digit b (k-i)) ≤ r := by
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), if i < r then 1 else 0 := by
      apply Finset.sum_le_sum
      intro i _
      split
      · exact (Nat.mul_le_mul (ha' i) (hb' (k-i))).trans (by decide)
      · rw [digit_eq_zero_of_lt ha (by omega), zero_mul]
    _ = ((Finset.range (k+1)).filter (fun i => i < r)).card := by
      rw [← Finset.sum_filter]
      simp
    _ ≤ (Finset.range r).card := by
      apply Finset.card_le_card
      intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    _ = r := Finset.card_range r


lemma kMul_sound {r d G a b : ℕ} (hr : r ≤ 300) (hd : 2 * d < r) (hd0 : 0 < d)
    (hG : checkBin d G = true) (hGsum : sumDigits d G ≤ 4)
    (ha : checkBin r a = true) (hb : checkBin r b = true) :
    checkBin r (kMul r (B ^ r) G a b) = true ∧
    (Polynomial.X ^ r + toPolyN d G) ∣
      toPolyN r (kMul r (B ^ r) G a b) - toPolyN r a * toPolyN r b := by
  rw [kMul_eq]
  rcases checkBin_spec d G hG with ⟨hG_lt, hG_dig⟩
  rcases checkBin_spec r a ha with ⟨ha_lt, ha_dig⟩
  rcases checkBin_spec r b hb with ⟨hb_lt, hb_dig⟩
  set F : Polynomial (ZMod 2) := Polynomial.X ^ r + toPolyN d G
  have hXr_dvd : F ∣ Polynomial.X ^ r - toPolyN d G := by
    have hsub : Polynomial.X ^ r - toPolyN d G = F := by
      ext k
      simp only [F, Polynomial.coeff_sub, Polynomial.coeff_add]
      have := zmod2_add_self ((toPolyN d G).coeff k)
      have hneg : -(toPolyN d G).coeff k = (toPolyN d G).coeff k := by
        rw [neg_eq_iff_add_eq_zero]; exact this
      rw [sub_eq_add_neg, hneg]
    rw [hsub]
  -- Step 1: p = a * b
  have hp_bound : ∀ k < r + r, (∑ i ∈ Finset.range (k + 1), digit a i * digit b (k - i)) < B := by
    intro k hk
    have hle : ∑ i ∈ Finset.range (k + 1), digit a i * digit b (k - i) ≤ ∑ _i ∈ Finset.range (k + 1), 1 :=
      Finset.sum_le_sum fun i _ => by nlinarith [ha_dig i, hb_dig (k - i)]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hle
    have : B = 8192 := rfl
    omega
  obtain ⟨hp_lt, hp_dig, hp_poly⟩ := carryfree_mul ha_lt hb_lt hp_bound
  set p := a * b
  have hp_dig_le : ∀ k, digit p k ≤ 300 := by
    intro k
    by_cases hk : k < r + r
    · rw [hp_dig k hk]
      exact (height_contraction ha_lt ha_dig hb_dig k).trans hr
    · rw [digit_eq_zero_of_lt hp_lt (by omega)]; omega
  -- Step 2: p1 = (p % B^r) + (p / B^r) * G
  have hplo_lt : p % B ^ r < B ^ r := Nat.mod_lt p (pow_pos B_pos r)
  have hphi_lt : p / B ^ r < B ^ r := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos B_pos r), ← pow_add]
    exact hp_lt
  have hphiG_bound : ∀ k < r + d,
      (∑ i ∈ Finset.range (k + 1), digit (p / B ^ r) i * digit G (k - i)) < B := by
    intro k hk
    have hle : ∑ i ∈ Finset.range (k + 1), digit (p / B ^ r) i * digit G (k - i) ≤
        300 * ∑ i ∈ Finset.range (k + 1), digit G (k - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have := hp_dig_le (i + r)
      rw [digit_div_Bpow]
      exact Nat.mul_le_mul_right _ this
    have hsumG : ∑ i ∈ Finset.range (k + 1), digit G (k - i) ≤ 4 := le_trans (sum_digit_reflect_le hG_lt k) hGsum
    have : B = 8192 := rfl
    omega
  obtain ⟨hphiG_lt, hphiG_dig, hphiG_poly⟩ := carryfree_mul hphi_lt hG_lt hphiG_bound
  have hphiG_le : ∀ k, digit ((p / B ^ r) * G) k ≤ 1200 := by
    intro k
    by_cases hk : k < r + d
    · rw [hphiG_dig k hk]
      have hle : ∑ i ∈ Finset.range (k + 1), digit (p / B ^ r) i * digit G (k - i) ≤
          300 * ∑ i ∈ Finset.range (k + 1), digit G (k - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [digit_div_Bpow]
        exact Nat.mul_le_mul_right _ (hp_dig_le (i + r))
      have hsumG : ∑ i ∈ Finset.range (k + 1), digit G (k - i) ≤ 4 := le_trans (sum_digit_reflect_le hG_lt k) hGsum
      omega
    · rw [digit_eq_zero_of_lt hphiG_lt (by omega)]; omega
  have hplo_lt_rd : p % B ^ r < B ^ (r + d) :=
    lt_of_lt_of_le hplo_lt (Nat.pow_le_pow_right B_pos (by omega))
  have hp1_bound : ∀ k < r + d, digit (p % B ^ r) k + digit ((p / B ^ r) * G) k < B := by
    intro k _
    have h1 : digit (p % B ^ r) k ≤ 300 := by
      rw [digit_mod_Bpow]; split_ifs <;> [exact hp_dig_le k; omega]
    have h2 := hphiG_le k
    have : B = 8192 := rfl
    omega
  obtain ⟨hp1_lt, hp1_dig, hp1_poly⟩ := carryfree_add hplo_lt_rd hphiG_lt hp1_bound
  set p1 := (p % B ^ r) + (p / B ^ r) * G
  have hp1_le : ∀ k, digit p1 k ≤ 1500 := by
    intro k
    by_cases hk : k < r + d
    · rw [hp1_dig k hk]
      have h1 : digit (p % B ^ r) k ≤ 300 := by
        rw [digit_mod_Bpow]; split_ifs <;> [exact hp_dig_le k; omega]
      linarith [hphiG_le k]
    · rw [digit_eq_zero_of_lt hp1_lt (by omega)]; omega
  -- Step 3: p2 = (p1 % B^r) + (p1 / B^r) * G
  have hp1lo_lt : p1 % B ^ r < B ^ r := Nat.mod_lt p1 (pow_pos B_pos r)
  have hp1hi_lt : p1 / B ^ r < B ^ d := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos B_pos r), ← pow_add, add_comm]
    exact hp1_lt
  have hp1hiG_bound : ∀ k < d + d,
      (∑ i ∈ Finset.range (k + 1), digit (p1 / B ^ r) i * digit G (k - i)) < B := by
    intro k _
    have hle : ∑ i ∈ Finset.range (k + 1), digit (p1 / B ^ r) i * digit G (k - i) ≤
        1500 * ∑ i ∈ Finset.range (k + 1), digit G (k - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [digit_div_Bpow]
      exact Nat.mul_le_mul_right _ (hp1_le (i + r))
    have hsumG : ∑ i ∈ Finset.range (k + 1), digit G (k - i) ≤ 4 := le_trans (sum_digit_reflect_le hG_lt k) hGsum
    have : B = 8192 := rfl
    omega
  obtain ⟨hp1hiG_lt, hp1hiG_dig, hp1hiG_poly⟩ := carryfree_mul hp1hi_lt hG_lt hp1hiG_bound
  have hp1hiG_le : ∀ k, digit ((p1 / B ^ r) * G) k ≤ 6000 := by
    intro k
    by_cases hk : k < d + d
    · rw [hp1hiG_dig k hk]
      have hle : ∑ i ∈ Finset.range (k + 1), digit (p1 / B ^ r) i * digit G (k - i) ≤
          1500 * ∑ i ∈ Finset.range (k + 1), digit G (k - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [digit_div_Bpow]
        exact Nat.mul_le_mul_right _ (hp1_le (i + r))
      have hsumG : ∑ i ∈ Finset.range (k + 1), digit G (k - i) ≤ 4 := le_trans (sum_digit_reflect_le hG_lt k) hGsum
      omega
    · rw [digit_eq_zero_of_lt hp1hiG_lt (by omega)]; omega
  have hp1hiG_lt_r : (p1 / B ^ r) * G < B ^ r :=
    lt_of_lt_of_le hp1hiG_lt (Nat.pow_le_pow_right B_pos (by omega))
  have hp2_bound : ∀ k < r, digit (p1 % B ^ r) k + digit ((p1 / B ^ r) * G) k < B := by
    intro k hk
    have h1 : digit (p1 % B ^ r) k ≤ 1500 := by
      rw [digit_mod_Bpow, if_pos hk]; exact hp1_le k
    have h2 := hp1hiG_le k
    have : B = 8192 := rfl
    omega
  obtain ⟨hp2_lt, _, hp2_poly⟩ := carryfree_add hp1lo_lt hp1hiG_lt_r hp2_bound
  set p2 := (p1 % B ^ r) + (p1 / B ^ r) * G
  have hcheck : ∀ n x, checkBin n (mod2Digits n x) = true := by
    intro n
    induction n with
    | zero => intro x; simp [checkBin, mod2Digits]
    | succ n ih =>
      intro x
      simp only [checkBin, Bool.and_eq_true, decide_eq_true_eq]
      have hmod2 : x % 2 < B := lt_of_lt_of_le (Nat.mod_lt x (by decide)) (by decide)
      refine ⟨?_, ?_⟩
      · rw [mod2Digits, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmod2]
        omega
      · rw [mod2Digits, Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt hmod2, zero_add]
        exact ih (x / B)
  refine ⟨hcheck r p2, ?_⟩
  -- Congruence chain mod F
  have h1 : toPolyN (r + d) p1 - toPolyN (r + r) p =
      -(Polynomial.X ^ r - toPolyN d G) * toPolyN r (p / B ^ r) := by
    rw [hp1_poly, toPolyN_eq_of_lt (by omega : r ≤ r + d) hplo_lt, hphiG_poly]
    have hsp := toPolyN_split (r := r) (n := r + r) (p := p) (by omega)
    rw [Nat.add_sub_cancel] at hsp
    rw [hsp]; ring
  have hdvd1 : F ∣ toPolyN (r + d) p1 - toPolyN (r + r) p := by
    rw [h1]
    exact dvd_mul_of_dvd_left (dvd_neg.mpr hXr_dvd) _
  have h2 : toPolyN r p2 - toPolyN (r + d) p1 =
      -(Polynomial.X ^ r - toPolyN d G) * toPolyN d (p1 / B ^ r) := by
    rw [hp2_poly, toPolyN_eq_of_lt (by omega : d + d ≤ r) hp1hiG_lt, hp1hiG_poly]
    have hsp := toPolyN_split (r := r) (n := r + d) (p := p1) (by omega)
    rw [Nat.add_sub_cancel_left] at hsp
    rw [hsp]; ring
  have hdvd2 : F ∣ toPolyN r p2 - toPolyN (r + d) p1 := by
    rw [h2]
    exact dvd_mul_of_dvd_left (dvd_neg.mpr hXr_dvd) _
  have htot : toPolyN r (kMulRaw r (B ^ r) G a b) - toPolyN r a * toPolyN r b =
      (toPolyN r p2 - toPolyN (r + d) p1) + (toPolyN (r + d) p1 - toPolyN (r + r) p) := by
    change toPolyN r (mod2Digits r p2) - toPolyN r a * toPolyN r b = _
    rw [toPolyN_mod2Digits, hp_poly]; ring
  rw [htot]
  exact dvd_add hdvd2 hdvd1

lemma kPowAux_sound {r d G : ℕ} (hr : r ≤ 300) (hd : 2 * d < r) (hd0 : 0 < d)
    (hG : checkBin d G = true) (hGsum : sumDigits d G ≤ 4) :
    ∀ n base e acc : ℕ, e < 2 ^ n →
      checkBin r base = true → checkBin r acc = true →
      checkBin r (kPowAux r (B ^ r) G n base e acc) = true ∧
      (Polynomial.X ^ r + toPolyN d G) ∣
        toPolyN r (kPowAux r (B ^ r) G n base e acc) - toPolyN r acc * (toPolyN r base) ^ e
  | 0, base, e, acc, he, _, hacc => by
      have he0 : e = 0 := by simp at he; omega
      subst he0
      simp [kPowAux, hacc]
  | n + 1, base, e, acc, he, hbase, hacc => by
      unfold kPowAux
      split_ifs with he0 hodd
      · subst he0
        simp [hacc]
      · obtain ⟨hacc'_bin, hacc'_dvd⟩ := kMul_sound hr hd hd0 hG hGsum hacc hbase
        obtain ⟨hsq_bin, hsq_dvd⟩ := kMul_sound hr hd hd0 hG hGsum hbase hbase
        have he_half : e / 2 < 2 ^ n := by
          rw [Nat.div_lt_iff_lt_mul (by decide)]
          simpa [pow_succ] using he
        obtain ⟨hres_bin, hres_dvd⟩ :=
          kPowAux_sound hr hd hd0 hG hGsum n (kMul r (B ^ r) G base base) (e / 2)
            (kMul r (B ^ r) G acc base) he_half hsq_bin hacc'_bin
        refine ⟨hres_bin, ?_⟩
        set F := Polynomial.X ^ r + toPolyN d G
        set R := toPolyN r (kPowAux r (B ^ r) G n (kMul r (B ^ r) G base base) (e / 2)
            (kMul r (B ^ r) G acc base))
        set A := toPolyN r acc
        set U := toPolyN r base
        set A' := toPolyN r (kMul r (B ^ r) G acc base)
        set U2 := toPolyN r (kMul r (B ^ r) G base base)
        have hpow_dvd : F ∣ U2 ^ (e / 2) - (U * U) ^ (e / 2) :=
          dvd_trans hsq_dvd (sub_dvd_pow_sub_pow U2 (U * U) (e / 2))
        have he_eq : e = 2 * (e / 2) + 1 := by omega
        have hU_pow : U ^ e = (U * U) ^ (e / 2) * U := by
          conv_lhs => rw [he_eq, pow_add, pow_mul, pow_one, sq]
        have hdecomp : R - A * U ^ e =
            (R - A' * U2 ^ (e / 2)) +
            A' * (U2 ^ (e / 2) - (U * U) ^ (e / 2)) +
            (A' - A * U) * (U * U) ^ (e / 2) := by
          rw [hU_pow]; ring
        rw [hdecomp]
        exact dvd_add (dvd_add hres_dvd (dvd_mul_of_dvd_right hpow_dvd A'))
          (dvd_mul_of_dvd_left hacc'_dvd _)
      · obtain ⟨hsq_bin, hsq_dvd⟩ := kMul_sound hr hd hd0 hG hGsum hbase hbase
        have he_half : e / 2 < 2 ^ n := by
          rw [Nat.div_lt_iff_lt_mul (by decide)]
          simpa [pow_succ] using he
        obtain ⟨hres_bin, hres_dvd⟩ :=
          kPowAux_sound hr hd hd0 hG hGsum n (kMul r (B ^ r) G base base) (e / 2)
            acc he_half hsq_bin hacc
        refine ⟨hres_bin, ?_⟩
        set F := Polynomial.X ^ r + toPolyN d G
        set R := toPolyN r (kPowAux r (B ^ r) G n (kMul r (B ^ r) G base base) (e / 2) acc)
        set A := toPolyN r acc
        set U := toPolyN r base
        set U2 := toPolyN r (kMul r (B ^ r) G base base)
        have hpow_dvd : F ∣ U2 ^ (e / 2) - (U * U) ^ (e / 2) :=
          dvd_trans hsq_dvd (sub_dvd_pow_sub_pow U2 (U * U) (e / 2))
        have he_eq : e = 2 * (e / 2) := by omega
        have hU_pow : U ^ e = (U * U) ^ (e / 2) := by
          conv_lhs => rw [he_eq, pow_mul, sq]
        have hdecomp : R - A * U ^ e =
            (R - A * U2 ^ (e / 2)) + A * (U2 ^ (e / 2) - (U * U) ^ (e / 2)) := by
          rw [hU_pow]; ring
        rw [hdecomp]
        exact dvd_add hres_dvd (dvd_mul_of_dvd_right hpow_dvd A)

lemma checkBin_one {r : ℕ} (hr : 0 < r) : checkBin r 1 = true := by
  cases r with
  | zero => omega
  | succ r =>
    simp only [checkBin, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by decide, ?_⟩
    have hdiv : 1 / B = 0 := by decide
    rw [hdiv]
    clear hr
    induction r with
    | zero => simp [checkBin]
    | succ r ih => simp [checkBin, ih]

lemma kPow_sound {r d G a e : ℕ} (hr : r ≤ 300) (hd : 2 * d < r) (hd0 : 0 < d)
    (he_lt : e < 2 ^ 300)
    (hG : checkBin d G = true) (hGsum : sumDigits d G ≤ 4) (ha : checkBin r a = true) :
    checkBin r (kPow r (B ^ r) G a e) = true ∧
    (Polynomial.X ^ r + toPolyN d G) ∣
      toPolyN r (kPow r (B ^ r) G a e) - (toPolyN r a) ^ e := by
  have hrpos : 0 < r := by omega
  obtain ⟨hb, hdvd⟩ := kPowAux_sound hr hd hd0 hG hGsum 300 a e 1
    he_lt ha (checkBin_one hrpos)
  rw [toPolyN_one hrpos, one_mul] at hdvd
  exact ⟨hb, hdvd⟩

lemma toPolyN_add_one {r a : ℕ} (hr : 0 < r) (ha : checkBin r a = true) :
    checkBin r (mod2Digits r (a + 1)) = true ∧
    toPolyN r (mod2Digits r (a + 1)) = 1 + toPolyN r a := by
  rcases checkBin_spec r a ha with ⟨ha_lt, ha_dig⟩
  have h1_lt : 1 < B ^ r := one_lt_pow₀ B_gt_one (by omega)
  have hbound : ∀ k < r, digit a k + digit 1 k < B := by
    intro k _
    have h1 : digit a k ≤ 1 := ha_dig k
    have h2 : digit 1 k ≤ 1 := by
      cases k with
      | zero => simp [digit, B]
      | succ k => rw [digit_eq_zero_of_lt (n := 1) (by decide) (by omega)]; omega
    have : B = 8192 := rfl
    omega
  obtain ⟨_, _, hadd⟩ := carryfree_add ha_lt h1_lt hbound
  have hcheck : ∀ n x, checkBin n (mod2Digits n x) = true := by
    intro n
    induction n with
    | zero => intro x; simp [checkBin, mod2Digits]
    | succ n ih =>
      intro x
      simp only [checkBin, Bool.and_eq_true, decide_eq_true_eq]
      have hmod2 : x % 2 < B := lt_of_lt_of_le (Nat.mod_lt x (by decide)) (by decide)
      refine ⟨?_, ?_⟩
      · rw [mod2Digits, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmod2]; omega
      · rw [mod2Digits, Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt hmod2, zero_add]; exact ih (x / B)
  refine ⟨hcheck r (a + 1), ?_⟩
  rw [toPolyN_mod2Digits, hadd, toPolyN_one hr, add_comm]

/- Part 4: Polynomial-to-Ducci bridge -/

lemma toPolyN_degree_lt (n x : ℕ) : (toPolyN n x).degree < n :=
  (Polynomial.degree_lt_iff_coeff_zero (toPolyN n x) n).mpr fun k hk => by
    rw [toPolyN_coeff, if_neg (by omega)]

lemma F_monic {r d G : ℕ} (hdr : d < r) :
    (Polynomial.X ^ r + toPolyN d G).Monic ∧
    (Polynomial.X ^ r + toPolyN d G).natDegree = r := by
  have hdeg : (toPolyN d G).degree < (Polynomial.X ^ r : Polynomial (ZMod 2)).degree := by
    rw [Polynomial.degree_X_pow]
    exact lt_trans (toPolyN_degree_lt d G) (WithBot.coe_lt_coe.mpr hdr)
  have hmon : (Polynomial.X ^ r + toPolyN d G).Monic :=
    (Polynomial.monic_X_pow r).add_of_left hdeg
  have hnd : (Polynomial.X ^ r + toPolyN d G).natDegree = r := by
    have hdeq : (Polynomial.X ^ r + toPolyN d G).degree = (r : WithBot ℕ) := by
      rw [Polynomial.degree_add_eq_left_of_degree_lt hdeg, Polynomial.degree_X_pow]
    exact Polynomial.natDegree_eq_of_degree_eq_some hdeq
  exact ⟨hmon, hnd⟩

lemma modByMonic_eq_of_dvd {F P Q : Polynomial (ZMod 2)} (hF : F.Monic) (hdvd : F ∣ P - Q) :
    P %ₘ F = Q %ₘ F := by
  rcases hdvd with ⟨C, hC⟩
  have hP : P = Q + F * C := by linear_combination hC
  rw [hP, Polynomial.add_modByMonic,
    (Polynomial.modByMonic_eq_zero_iff_dvd hF).mpr (dvd_mul_right F C), add_zero]

lemma pow_mod_dvd {F A : Polynomial (ZMod 2)} {N : ℕ} (_hN : 0 < N) (hAN : F ∣ A ^ N - 1) (k : ℕ) :
    F ∣ A ^ k - A ^ (k % N) := by
  have hdm : k = N * (k / N) + k % N := (Nat.div_add_mod k N).symm
  have hpow : A ^ k = (A ^ N) ^ (k / N) * A ^ (k % N) := by
    conv_lhs => rw [hdm, pow_add, pow_mul]
  rw [hpow]
  have h1 : (A ^ N) ^ (k / N) * A ^ (k % N) - A ^ (k % N) =
      ((A ^ N) ^ (k / N) - 1 ^ (k / N)) * A ^ (k % N) := by simp [sub_mul]
  rw [h1]
  exact dvd_mul_of_dvd_left (dvd_trans hAN (sub_dvd_pow_sub_pow (A ^ N) 1 (k / N))) _

lemma ducci_poly_iterate {F A : Polynomial (ZMod 2)} {N b : ℕ} (hF : F.Monic)
    (hN : 0 < N) (hAN : F ∣ A ^ N - 1) :
    ∀ t : ℕ, ∀ i : Fin N,
      ducci^[t] (fun j : Fin N => (A ^ j.val %ₘ F).coeff b) i =
      (((1 + A) ^ t * A ^ i.val) %ₘ F).coeff b
  | 0, i => by simp
  | t + 1, i => by
      rw [Function.iterate_succ_apply', ducci]
      rw [ducci_poly_iterate hF hN hAN t i, ducci_poly_iterate hF hN hAN t (finRotate N i)]
      rw [finRotate_val hN]
      have hstep : F ∣ (1 + A) ^ t * A ^ ((i.val + 1) % N) - (1 + A) ^ t * A ^ (i.val + 1) := by
        have h1 := pow_mod_dvd hN hAN (i.val + 1)
        have h2 : (1 + A) ^ t * A ^ ((i.val + 1) % N) - (1 + A) ^ t * A ^ (i.val + 1) =
            -(1 + A) ^ t * (A ^ (i.val + 1) - A ^ ((i.val + 1) % N)) := by ring
        rw [h2]
        exact dvd_mul_of_dvd_right h1 _
      rw [modByMonic_eq_of_dvd hF hstep, ← Polynomial.coeff_add, ← Polynomial.add_modByMonic]
      congr 2
      ring

lemma contradiction_of_kronecker_witness
    {r d G p N m e alpha gamma b_u b_l : ℕ}
    (hr : r ≤ 300) (hd : 2 * d < r) (hd0 : 0 < d)
    (hp_odd : Odd p) (hN_odd : Odd N) (he_pos : 0 < e)
    (hp_lt : p < 2 ^ 300) (hN_lt : N < 2 ^ 300) (he_lt : e < 2 ^ 300)
    (hp_unif : nontrivialCycleLengths p = {m})
    (hN_unif : nontrivialCycleLengths N = {m})
    (hG : checkBin d G = true) (hGsum : sumDigits d G ≤ 4)
    (ha : checkBin r alpha = true) (hg : checkBin r gamma = true)
    (hbu : b_u < r) (hbl : b_l < r)
    (ha_pow : kPow r (B ^ r) G alpha p = 1)
    (hg_pow : kPow r (B ^ r) G gamma N = 1)
    (hg1_pow : kPow r (B ^ r) G (mod2Digits r (gamma + 1)) e = 1)
    (hu_nz : digit (mod2Digits r (gamma + 1)) b_u % 2 = 1)
    (hl_neq : digit (kMul r (B ^ r) G
        (kPow r (B ^ r) G (mod2Digits r (alpha + 1)) e)
        (mod2Digits r (alpha + 1))) b_l % 2 ≠
      digit (mod2Digits r (alpha + 1)) b_l % 2) :
    False := by
  have hrpos : 0 < r := by omega
  have hdr : d < r := by omega
  have hp_pos : 0 < p := by rcases hp_odd with ⟨k, rfl⟩; omega
  have hN_pos : 0 < N := by rcases hN_odd with ⟨k, rfl⟩; omega
  set F : Polynomial (ZMod 2) := Polynomial.X ^ r + toPolyN d G
  obtain ⟨hF_monic, hF_deg⟩ := F_monic (G := G) hdr
  have hF_degree : F.degree = (r : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hF_monic.ne_zero, hF_deg]
  have hmod_toPolyN : ∀ x : ℕ, toPolyN r x %ₘ F = toPolyN r x := fun x =>
    Polynomial.modByMonic_eq_self_iff hF_monic |>.mpr (by rw [hF_degree]; exact toPolyN_degree_lt r x)
  -- Upper bound: m | e from gamma on Fin N
  obtain ⟨hg1_bin, hg1_poly⟩ := toPolyN_add_one hrpos hg
  obtain ⟨_, hg_dvd⟩ := kPow_sound hr hd hd0 hN_lt hG hGsum hg (e := N)
  rw [hg_pow, toPolyN_one hrpos] at hg_dvd
  have hGN_dvd : F ∣ (toPolyN r gamma) ^ N - 1 := by
    simpa [dvd_neg] using dvd_neg.mpr hg_dvd
  obtain ⟨_, hg1e_dvd⟩ := kPow_sound hr hd hd0 he_lt hG hGsum hg1_bin (e := e)
  rw [hg1_pow, toPolyN_one hrpos, hg1_poly] at hg1e_dvd
  have hG1e_dvd : F ∣ (1 + toPolyN r gamma) ^ e - 1 := by
    simpa [dvd_neg] using dvd_neg.mpr hg1e_dvd
  let vN : Fin N → ZMod 2 := fun j => ((toPolyN r gamma) ^ j.val %ₘ F).coeff b_u
  let u : Fin N → ZMod 2 := ducci vN
  have hu_per : u ∈ Function.periodicPts ducci :=
    mem_periodicPts_of_sum_eq_zero hN_odd (sum_ducci vN)
  have hu_ne : u ≠ 0 := by
    intro h0
    have hval := congrFun h0 ⟨0, hN_pos⟩
    have h1 : u ⟨0, hN_pos⟩ = (((1 + toPolyN r gamma) ^ 1 * (toPolyN r gamma) ^ 0) %ₘ F).coeff b_u :=
      ducci_poly_iterate hF_monic hN_pos hGN_dvd 1 ⟨0, hN_pos⟩
    rw [hval, pow_one, pow_zero, mul_one, ← hg1_poly, hmod_toPolyN, toPolyN_coeff, if_pos hbu,
      coeff_eq_mod2, hu_nz] at h1
    exact (by decide : (0 : ZMod 2) ≠ (1 : ZMod 2)) h1
  have hu_fix : ducci^[e] u = u := by
    ext i
    change ducci^[e + 1] vN i = ducci^[1] vN i
    rw [ducci_poly_iterate hF_monic hN_pos hGN_dvd (e + 1) i,
        ducci_poly_iterate hF_monic hN_pos hGN_dvd 1 i]
    congr 1
    apply modByMonic_eq_of_dvd hF_monic
    have hdiff : (1 + toPolyN r gamma) ^ (e + 1) * (toPolyN r gamma) ^ i.val -
        (1 + toPolyN r gamma) ^ 1 * (toPolyN r gamma) ^ i.val =
        ((1 + toPolyN r gamma) ^ e - 1) * ((1 + toPolyN r gamma) * (toPolyN r gamma) ^ i.val) := by ring
    rw [hdiff]
    exact dvd_mul_of_dvd_left hG1e_dvd _
  have hm_eq_u : Function.minimalPeriod ducci u = m :=
    minimalPeriod_eq_of_uniform hN_unif hu_ne hu_per
  have hm_dvd_e : m ∣ e := by
    rw [← hm_eq_u]
    exact Function.IsPeriodicPt.minimalPeriod_dvd hu_fix
  -- Lower bound: not (m | e) from alpha on Fin p
  obtain ⟨ha1_bin, ha1_poly⟩ := toPolyN_add_one hrpos ha
  obtain ⟨_, ha_dvd⟩ := kPow_sound hr hd hd0 hp_lt hG hGsum ha (e := p)
  rw [ha_pow, toPolyN_one hrpos] at ha_dvd
  have hAp_dvd : F ∣ (toPolyN r alpha) ^ p - 1 := by
    simpa [dvd_neg] using dvd_neg.mpr ha_dvd
  obtain ⟨ha1e_bin, ha1e_dvd⟩ := kPow_sound hr hd hd0 he_lt hG hGsum ha1_bin (e := e)
  obtain ⟨_, hmul_dvd⟩ := kMul_sound hr hd hd0 hG hGsum ha1e_bin ha1_bin
  set A1 := toPolyN r (mod2Digits r (alpha + 1))
  set A1e := toPolyN r (kPow r (B ^ r) G (mod2Digits r (alpha + 1)) e)
  set A1e1 := toPolyN r (kMul r (B ^ r) G (kPow r (B ^ r) G (mod2Digits r (alpha + 1)) e)
      (mod2Digits r (alpha + 1)))
  have hA1e1_dvd : F ∣ A1e1 - (1 + toPolyN r alpha) ^ (e + 1) := by
    have hdiff : A1e1 - (1 + toPolyN r alpha) ^ (e + 1) =
        (A1e1 - A1e * A1) + (A1e - A1 ^ e) * A1 := by
      rw [ha1_poly]; ring
    rw [hdiff]
    exact dvd_add hmul_dvd (dvd_mul_of_dvd_left ha1e_dvd A1)
  let vp : Fin p → ZMod 2 := fun j => ((toPolyN r alpha) ^ j.val %ₘ F).coeff b_l
  let w : Fin p → ZMod 2 := ducci vp
  have hw_per : w ∈ Function.periodicPts ducci :=
    mem_periodicPts_of_sum_eq_zero hp_odd (sum_ducci vp)
  have hw_not_fix : ducci^[e] w ≠ w := by
    intro hfix
    have hval := congrFun hfix ⟨0, hp_pos⟩
    change ducci^[e + 1] vp ⟨0, hp_pos⟩ = ducci^[1] vp ⟨0, hp_pos⟩ at hval
    rw [ducci_poly_iterate hF_monic hp_pos hAp_dvd (e + 1) ⟨0, hp_pos⟩,
        ducci_poly_iterate hF_monic hp_pos hAp_dvd 1 ⟨0, hp_pos⟩] at hval
    simp only [pow_zero, mul_one, pow_one] at hval
    rw [← modByMonic_eq_of_dvd hF_monic hA1e1_dvd, hmod_toPolyN, ← ha1_poly, hmod_toPolyN] at hval
    rw [toPolyN_coeff, toPolyN_coeff, if_pos hbl, if_pos hbl, coeff_eq_mod2, coeff_eq_mod2] at hval
    have hmod_eq : digit (kMul r (B ^ r) G
        (kPow r (B ^ r) G (mod2Digits r (alpha + 1)) e)
        (mod2Digits r (alpha + 1))) b_l % 2 =
        digit (mod2Digits r (alpha + 1)) b_l % 2 := by
      have hcast := (ZMod.natCast_eq_natCast_iff _ _ 2).mp hval
      simpa [Nat.ModEq] using hcast
    exact hl_neq hmod_eq
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0] at hw_not_fix
    exact hw_not_fix (ducci_iterate_zero e)
  have hm_eq_w : Function.minimalPeriod ducci w = m :=
    minimalPeriod_eq_of_uniform hp_unif hw_ne hw_per
  have hw_fix_m : ducci^[m] w = w := ducci_iterate_uniform_eq hp_unif hw_per
  rcases hm_dvd_e with ⟨k, rfl⟩
  have hfix_e : ducci^[m * k] w = w := by
    rw [mul_comm, Function.iterate_mul]
    exact Function.IsPeriodicPt.iterate hw_fix_m k
  exact hw_not_fix hfix_e

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_311_11471 {m : ℕ}
    (_h₁ : nontrivialCycleLengths 311 = {m})
    (h₂ : nontrivialCycleLengths (311 * 11471) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 155) (d := 8) (G := 0x80000020010000000000001)
    (p := (311 * 11471)) (N := (311 * 11471)) (m := m)
    (e := 1473287940857765038511779065238188527878964257)
    (alpha := 0x200000000000000000000004002001000000000200000080040000010000000000001000800400000000080040020010000000002000000000000200100080000020000000000002000000800000000100000040020010000004000000000800400200100080040000010000000002000000800400000100080000000010008000000001000800400200100000000000000008004000000000800000200100000040020010000000000000000000000200000000040000010008004002001000800000200100080040000010000000002001000800000000000080040000000000000002001000000400200100000040000000008000002000)
    (gamma := 0x20000000000000001000000400000000080040000000000004000000000000000000000000040020010000004000000000000400200100000040020000008000000001000800400200000000000000000000004000001000800000000000080000020010008004002000000000400200100000000020010000004000001000000400000100000000000010008004000001000800000200100080000000010000004002001000000400200000000000020010008004000000000000400200100000000000000008000000000000000400000000000040020010000000002000000800000200000080040020010008004002001)
    (b_u := 1) (b_l := 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₂ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_311_73471 {m : ℕ}
    (h₁ : nontrivialCycleLengths 311 = {m})
    (h₂ : nontrivialCycleLengths (311 * 73471) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 155) (d := 8) (G := 0x80000020010000000000001)
    (p := 311) (N := (311 * 73471)) (m := m)
    (e := 1473287940857765038511779065238188527878964257)
    (alpha := 0x200000000040020000008004002001000800400000100080000020010000000002000000000400000100000040000010000000000000000000400200100080000020000008000002001000800400000000000000020010000004000000000000400200100000040000000008004000001000800400000000000000020010000004002000000000400000100000000020000000004000000000800000000100080040000010000000002001000000000200100000000000000008000000001000800400200000000040020000000004002000000800400000100000000020010008000000000000000000000100080040000000008000002000)
    (gamma := 0x400200000080040020000008000002001000800400200100000040020000000000000000000800000000000000000000010008004002001000000000200100080000020010008000002001000000400000000000040000010008000000000000000400000000080040020010008004000001000800000200000000000020010008004000000000000400000100080040020000000000000001000800000200000080040020000008000002000000800400200000000040000010008000000000000800000200100080040000010008004002001000000000200100000000020000000000000001000800400000100080000020000000000002001)
    (b_u := 1) (b_l := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₁ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_311_4649919401 {m : ℕ}
    (_h₁ : nontrivialCycleLengths 311 = {m})
    (h₂ : nontrivialCycleLengths (311 * 4649919401) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 155) (d := 8) (G := 0x80000020010000000000001)
    (p := (311 * 4649919401)) (N := (311 * 4649919401)) (m := m)
    (e := 1473287940857765038511779065238188527878964257)
    (alpha := 0x80040000010000000002000000000400000100000000000000008000000001000000000000100000000000000000000002000000800000200000000000020000008004002000000800000200000000000020000000004000001000800400200100080040020000000000000000000800000000100080000000000000004002000000800000200000080000000000008004002001000800000200000080000020010008004000000000000000000000080040000010008000000001000000400200100000000020000008004002001000000000000100080040000010000000000000000800000000000080000000010008000002001)
    (gamma := 0x100000040000000008004000001000000400000100080000000000000000002000000800400000000000000020000000004000000000000400200000000000000000008000000001000000000000000080040020010008004000000000000400200100000040020000008004002000000800000200100080040020000008004002001000000000000100000040000010000000002001000000400200100080040000000008004000001000000000200100000040000000008004000001000000400000100080000000000008004000001000800000200100000040000010008004002000000000000200100000000000000000004002001)
    (b_u := 1) (b_l := 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₂ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_311_18158209813151 {m : ℕ}
    (_h₁ : nontrivialCycleLengths 311 = {m})
    (h₂ : nontrivialCycleLengths (311 * 18158209813151) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 155) (d := 8) (G := 0x80000020010000000000001)
    (p := (311 * 18158209813151)) (N := (311 * 18158209813151)) (m := m)
    (e := 1473287940857765038511779065238188527878964257)
    (alpha := 0x200100000000020000000004000000000000400000000000040000000008000002000000000400000000000000000010008000002000000800400000000000040020000000004002000000800000200000000000000000008004000000000800000200000000040000010008004002001000800000200100080000000010008004000001000000000000000000040000000000004000000000000400000100000040000000000000000000000800000000100000040020000000000002000000800400000100000040020010008004002000000000000000000000040020010008004000001000800400200000080000020000000004002000)
    (gamma := 0x200000000040020010000000002001000000400000100000040020010008004000001000000400000000000000020010008004000000000000000200100000040000010000000000001000000000000100080000020000000004000001000000400000000080000020010000004000001000800000000100000040000000008000000000000000400000100080040020000008004002001000800400000000080040000010000000002000000800400000000080000000000008000000001000000000000100000040000010000000000000000000000000100000000020000008000002001000800000000100000040000010000004000000)
    (b_u := 0) (b_l := 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₂ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_359_1433 {m : ℕ}
    (_h₁ : nontrivialCycleLengths 359 = {m})
    (h₂ : nontrivialCycleLengths (359 * 1433) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 179) (d := 5) (G := 0x10000004002001)
    (p := (359 * 1433)) (N := (359 * 1433)) (m := m)
    (e := 2134394903712937128632795302437756523145876214740393)
    (alpha := 0x400200000080000020010008004000000000800000000000080000020010008000002000000000400200100080040000010000000002001000000400000000080000020000008004002000000800400200000080000020010000000002000000800400200000080040020010000004000001000000400000000000000000010008004000001000000400200100080000000000000004000001000800400200000000040020010008000000000000000000200000000000000000000004000000000800400000100080000000000000000000000000000400000000000000000000008000002001000000000000100000040000000008000002001000000400200000080000000010008000002000000800400000100000000000000000000000000)
    (gamma := 0x400000000080000000000008000002000000800400000000000040000000008000002000000000000000000000040000000008004002000000000400200100080040020000000000002000000000400200000080040000010008000000001000800000000100000000000010008004000001000000000200000000040020000008000000000000000400000000000040020000008000000000000000000000100080000000000000000000001000000000200000000000000000008004002000000000000200000080040020010008000002000000800400000000080000000000008000000000000000400000000080040020000000004000000000800400000100080000000010000000002001000000400200000000000020010000000000001)
    (b_u := 4) (b_l := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₂ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_359_1489459109360039866456940197095433721664951999121 {m : ℕ}
    (_h₁ : nontrivialCycleLengths 359 = {m})
    (h₂ : nontrivialCycleLengths (359 * 1489459109360039866456940197095433721664951999121) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 179) (d := 5) (G := 0x10000004002001)
    (p := (359 * 1489459109360039866456940197095433721664951999121)) (N := (359 * 1489459109360039866456940197095433721664951999121)) (m := m)
    (e := 2134394903712937128632795302437756523145876214740393)
    (alpha := 0x400000100080040000010008000002000000800400000000000040020000000000000000000000400200100080040020010008000000001000000000200000000040020000008004002000000000400200100080000000010000000000001000000000200100080000000010000000002001000800000200100080000020000008000000000000000000200000080000000000008000000000000000400200000000000000000000000000000000000400000100000040000000008000002001000000400200000000000000000000004002001000800000200100000040020000008000000001000800000200100000040020010008000000001000000000200100000000000000000000000000000800400200000000040020000000000002001)
    (gamma := 0x400000000080040000000000004002000000000000000000000040000000000004002001000000000000000000040020010008004000001000800000200100080000020000008004000000000800400000100000000020000000000002000000000400200000000040020000000004002001000000000000000080040000000008000000001000000400200100000040000010008004000000000800000000000080040020000008004000000000800400200000080040000000000004000001000000000000000000000000000008004002001000800400200000080040020000000004002000000000400200100000040020010008000002001000800000200000000000020010008004002000000000400200000000000000000000004000000)
    (b_u := 0) (b_l := 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₂ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_367_55633 {m : ℕ}
    (_h₁ : nontrivialCycleLengths 367 = {m})
    (h₂ : nontrivialCycleLengths (367 * 55633) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 183) (d := 9) (G := 0x100080000000010000000000001)
    (p := (367 * 55633)) (N := (367 * 55633)) (m := m)
    (e := 1751423475275301552409539459600353352707130425352688201)
    (alpha := 0x2000000800000200100080000000000008004002001000000400200000000000020010000000002001000800000200000000040000010008000002001000000400000000080040000000000004000000000000400000100080040020010008004000000000800400000100080000000000008000000000000000400200000080000000000008000002001000800400000000000040000010008004000000000000400200000000000020000008004000000000800400000000080040000000008000000001000800400200000080040020000008004000001000000000200100080040000000000000000001000000400000100080040000000000000002001000800400200100000000000010000004002001000000000000100000000000010000000002000)
    (gamma := 0x2000000000400000100080000000010008004002000000000000000000000040000010000000000000000800000000000080000000010000004000001000000400000000080000020000000000002001000800400200100080000020010000004002001000800400200000080040000000000000002001000000000200000000040000000000004000001000800000200100080040000000008004002000000800000200000000000000000008000002001000800000000000080000020010008000000001000800000200000080040020010008000002001000000400000100080000020000000000000001000000400000100000040000010000004000000000800000000000000000000010000000002001000000000000000080000020000008004002000)
    (b_u := 0) (b_l := 11)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₂ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_367_37201708625305146303973352041 {m : ℕ}
    (_h₁ : nontrivialCycleLengths 367 = {m})
    (h₂ : nontrivialCycleLengths (367 * 37201708625305146303973352041) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 183) (d := 9) (G := 0x100080000000010000000000001)
    (p := (367 * 37201708625305146303973352041)) (N := (367 * 37201708625305146303973352041)) (m := m)
    (e := 1751423475275301552409539459600353352707130425352688201)
    (alpha := 0x800400200000000000000010008004002000000800400000100000040000010000004002001000800000000000000000020000000000002000000800400000100080040000000008004000001000000000000000000040000010008004002000000800400000100000000020000008004000000000000000000000000040020000008000002000000800000200100080040020000008004000001000800000000000080040020000008004002001000000000000000080040000000008000002001000000000200000080000020000008000000000000800000000100000040020000000000002001000800400200100000000020010008000002001000800000000100000000020010008000000001000800400200000000000020010008004002000)
    (gamma := 0x4000001000000400000100080040000010008000000000000000400000100080040000010000004002001000000000000000000000000000008000002001000800000000100000040020000000000000001000000400200100000000000010000000002000000000400000000000000020000000004000000000800400200100000040000000000004002001000000400200100000000020010000000002001000000400000100080040020010000000000000000800000200100000040020010000000002001000000000200100000000020010000000002000000000000200100080040000000000004000001000800000200100080000000000008000000001000000000200000000040020010008000002000000800400000000000040020000008004000000)
    (b_u := 0) (b_l := 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₂ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_383_7068569257 {m : ℕ}
    (_h₁ : nontrivialCycleLengths 383 = {m})
    (h₂ : nontrivialCycleLengths (383 * 7068569257) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 191) (d := 8) (G := 0x80040000010000000000001)
    (p := (383 * 7068569257)) (N := (383 * 7068569257)) (m := m)
    (e := 8194649785100105435816957471550478350003074992772891009)
    (alpha := 0x100000040000010008004000000000800400000100000040020000008000002001000000400200100080000000010008000002000000800400000100080000020010008004000000000800400200100080000000010008004000000000000000000100080040000010008004000001000000000200100000040000010000004002001000800000000100000000020010000000002001000000400200000000000000010008004002000000000400200100080000000000008004002000000000400200100000040020010000004002000000000400200000080000020010000000002000000800400000000000000000000000000000001000800000200100080000020000000004002000000000000200000080000020010000000002001000800000200100000040020010000000002001)
    (gamma := 0x400000000000000020010008000002001000800400200000080000000010000000000001000000000000100000000000010000004000000000800400000100000040020000008004002001000800400200000000040000010008000000000000000000200000000040020010000004002000000800000000000080000020010000004000000000800400200000080000020000000000000001000800000000100080000020010000004002001000800400000000000000000010008004002000000800400000100000000000010000004000001000800000200100000000000000000004000000000000400000000000040020000008000002000000800400200100080000000010000004002001000000000200100080040000000008004002001000000400000100080040020010008000000000)
    (b_u := 0) (b_l := 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₂ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_383_39940132241 {m : ℕ}
    (_h₁ : nontrivialCycleLengths 383 = {m})
    (h₂ : nontrivialCycleLengths (383 * 39940132241) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 191) (d := 8) (G := 0x80040000010000000000001)
    (p := (383 * 39940132241)) (N := (383 * 39940132241)) (m := m)
    (e := 8194649785100105435816957471550478350003074992772891009)
    (alpha := 0x400000100080000000010000004000000000800400200100000040020000000004000001000800000000000080000000010000004000001000800000000000080040000010008000002000000800400000000080000000010008000002000000800400000000000000000010008000000000000000400200000000000000000000000000001000800400200100000000000000000000002001000800400000100000000020000008004000000000000400000000080000020000000000002001000800400000100000000000010000004002001000800000200000000000020000000004000000000000400200100080000000000008004002001000800400200100080000000000000000000000000000000200000000000000010008004000000000800000000000080000000000000000000000)
    (gamma := 0x400000000080040020000008000002001000000000200000080000000000000000002001000800000200000000040000010008004002000000800400200100000040020010000000002001000800000000100000040020000000000000001000800000200100080040000010008004000000000800000000000080000020000000004002000000800000000100080040020010000000000000000000400200000080000000010000000002000000000000200100000040000010000000002000000000000000000080040000000000004000001000800400000000000000000000000000002001000000400000000000000020010000004002001000000400200100080040020000008004000001000800400200000080000020010008004000001000000400000000000040020000008000000000)
    (b_u := 0) (b_l := 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₂ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_383_332584516519201 {m : ℕ}
    (_h₁ : nontrivialCycleLengths 383 = {m})
    (h₂ : nontrivialCycleLengths (383 * 332584516519201) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 191) (d := 8) (G := 0x80040000010000000000001)
    (p := (383 * 332584516519201)) (N := (383 * 332584516519201)) (m := m)
    (e := 8194649785100105435816957471550478350003074992772891009)
    (alpha := 0x100080040020000008004000000000800000000100080000020000008000000000000800400000100000000000000008000000001000800400200100000040020010000000002000000800000200000080040000000000000000001000000400200000000000020010008000000001000800400200100000000000010000004002001000800400200000000000000010008000000000000000400000100000000000000000000000001000000000000100000040000000008004002000000000400200100000040000010000004000001000800000200000080000000010008000000000000000000200100000000020000008004000000000000400000000080000000000008000000000000000400000000080040000010000000002001000800000200000080040020010000004000001)
    (gamma := 0x80040000010000004002001000000000000100080000000010000000000001000000400200000080000020000008000000001000000400000000000040000010008000000000000800000200100080040000010008000002001000000400200100000040000010000004002000000000000000000080040000010008004002000000800400200100000040000010000000000000000800000200100000000000000000000000000000800400000000000040000000008004000000000000000000100000000020010008004002001000000400200100080040020010008004000001000800000200000000040020010008004002000000800400200100080040000010008004000001000000000000000000040020000000004002001000000400200000080040020000000004002000)
    (b_u := 0) (b_l := 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₂ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_383_87274497124602996457 {m : ℕ}
    (_h₁ : nontrivialCycleLengths 383 = {m})
    (h₂ : nontrivialCycleLengths (383 * 87274497124602996457) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 191) (d := 8) (G := 0x80040000010000000000001)
    (p := (383 * 87274497124602996457)) (N := (383 * 87274497124602996457)) (m := m)
    (e := 8194649785100105435816957471550478350003074992772891009)
    (alpha := 0x400200000000040000000000004000001000000000200000080040020000008000000001000800000000000080040020010000000002000000000000200000000040000010008004000001000000000000100080040000010008004002000000800400000000080000020010008000000001000800400000000000040020000008004000001000000400000000080040000010000000000000000000000000100080000000010000004000001000800400000000000040000010008000002001000800000000100080000000010000004002001000000000200000080040000000000000002001000000000000000080000020010008004002000000000000000000080040020010008000000000000000400200000000000000010000004002001000800000200100000040020000000004000000)
    (gamma := 0x400200100080000000000008000000001000000400000000080040020000008000002001000000000000100000000020010008004000000000800400200000000040000010000000000001000800000200100080000000000000000000001000800000200100000040000010000004002001000000000200100000000000000000000002000000800400200100080000000010000000000001000000000000100080040000000008004002000000800400200100080040000000008000000000000800400200100000040020010000004000000000000000200000000040020000008004002000000000000200000000000000000008000002001000000000000100080040000000008000000000000800400200000000000000000008000002000000000000000000000040020010008000002001)
    (b_u := 1) (b_l := 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₂ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_431_9719 {m : ℕ}
    (_h₁ : nontrivialCycleLengths 431 = {m})
    (h₂ : nontrivialCycleLengths (431 * 9719) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 43) (d := 7) (G := 0x40000010008000000001)
    (p := (431 * 9719)) (N := (431 * 9719)) (m := m)
    (e := 20408568497)
    (alpha := 0x20000008000002000000000400000100080040020000008000002001000800400200000080000020000000000002000000000000200100080040000000008000000000)
    (gamma := 0x40000000000000002001000000400000100080000020010000000000000000800000000000000000020010008000002001000800400000100080000020010008000002001)
    (b_u := 1) (b_l := 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₂ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_431_2099863 {m : ℕ}
    (_h₁ : nontrivialCycleLengths 431 = {m})
    (h₂ : nontrivialCycleLengths (431 * 2099863) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 43) (d := 7) (G := 0x40000010008000000001)
    (p := (431 * 2099863)) (N := (431 * 2099863)) (m := m)
    (e := 20408568497)
    (alpha := 0x40000000000004000000000000000200000000000000010008004002000000800000000100000000000010000000002000000000000200000000000000000000004002000)
    (gamma := 0x40000000000000002001000800000200100080000020000008004000000000800400000000000040020000008004000000000800400200100080000000010008000002000)
    (b_u := 0) (b_l := 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₂ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_439_2298041 {m : ℕ}
    (_h₁ : nontrivialCycleLengths 439 = {m})
    (h₂ : nontrivialCycleLengths (439 * 2298041) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 73) (d := 5) (G := 0x10008004000001)
    (p := (439 * 2298041)) (N := (439 * 2298041)) (m := m)
    (e := 21514198099633918969)
    (alpha := 0x800000000100080000000000000000000000000000000200000080000020010008000000001000800000000000000000020010008000000000000800400000100080000000000008000002000000800000000100080040000010000000002000000800400000100000040020010008000000000)
    (gamma := 0x1000800000200100080000020010000000002000000800400200100080040000010000004000000000800000200000080040000000000004000000000800400000000080040020000008004000001000800400000100000040020000008004000000000800000000100080000020000000004000000)
    (b_u := 0) (b_l := 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₂ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_439_9361973132609 {m : ℕ}
    (_h₁ : nontrivialCycleLengths 439 = {m})
    (h₂ : nontrivialCycleLengths (439 * 9361973132609) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 73) (d := 5) (G := 0x10008004000001)
    (p := (439 * 9361973132609)) (N := (439 * 9361973132609)) (m := m)
    (e := 21514198099633918969)
    (alpha := 0x1000800400000100080040020000000000002001000800400000100000040000000000004000000000800000200000080040020000000004002001000800400200100080000020010008004000000000800400000100080040020000000004002000000800000000100080000000010000000002001)
    (gamma := 0x800400200000000040020000000004000000000000000000000000000000000000000000001000000000000000080000000010008004000000000000000000000080040020010008000002001000000400200000080040000010008000002001000800400000100080040000000008004002000)
    (b_u := 0) (b_l := 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₂ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_463_4982397651178256151338302204762057 {m : ℕ}
    (_h₁ : nontrivialCycleLengths 463 = {m})
    (h₂ : nontrivialCycleLengths (463 * 4982397651178256151338302204762057) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 231) (d := 8) (G := 0x80000000010000004000001)
    (p := (463 * 4982397651178256151338302204762057)) (N := (463 * 4982397651178256151338302204762057)) (m := m)
    (e := 492981881913611699102482561591216103746507783726456182511608873128521)
    (alpha := 0x4002000000800000200000000000000000000000000001000000000200000080040020010008000002000000000400000000080040000010000004002001000000000000100080000000010008004002000000000000000000080000000000000000000000000000000200100000040000010000000002001000800400200000000040000010008004000001000000400200100080040000010000000002000000000000200000000000020000000000002000000800000000100000000000010000000000001000800400200000000040020000008000002000000000400200000000000000000000004002000000000000000000000040000010000004000001000000400000100080000020010008000000000000800000000000080040020000008000002000000800000000100000040020010008004000000000800400000000080000000000008000002000000000000000100080040000010008004002000000000400200000000000000000000000000001)
    (gamma := 0x4000001000000400000100000000000000008000002001000800400000000000000020000000000000000000000000000100080000000010008004000000000800400200100000040000010008004000001000000000000100000000000010008000000000000800400200000080040020000008000002001000800000200100080040020000000004000000000800400000100000040020010008004000001000800000200000080040020010000004002001000000000200000080040020010008000002001000800400200100080000020010008004002000000000000200000000040020000008004002001000000400000000000000000000008004002001000000400000000080040000000000004000001000800000000000000000020010000004000001000800400000100000000020010000004002000000000400200000000000020010008000002001000800400000000080040000000000004000001000000000200100000040020000000004000001)
    (b_u := 2) (b_l := 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₂ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_479_1913 {m : ℕ}
    (_h₁ : nontrivialCycleLengths 479 = {m})
    (h₂ : nontrivialCycleLengths (479 * 1913) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 239) (d := 13) (G := 0x1000000000000000080000000000000000002001)
    (p := (479 * 1913)) (N := (479 * 1913)) (m := m)
    (e := 1844308000812509738604694677184674859945181520746992649396248644355553)
    (alpha := 0x100000000000010000004002001000800000200100080040020010008000000000000800000200000080040000010008000002000000800400200000000000020000000000000000000000400200000080000020000008004002001000000000000100000000020000000004002000000000000000000000000000010000000000000000800400200100000040020000000000002000000800400000000000040020000000004002001000000000200000080000000010000000000000000800400000100000000020000008000000000000800400000000000040020000000000000000000000400200100000040020000000004002001000800400000100080040000010008004000001000800400200100080040020000000000002000000800400200100080040020000000004000001000800000000100000040000010008000000000000800000000000000040020010000000002001000800400200100000000020010000004000000000800400000100080000000000000000000000)
    (gamma := 0x200000080000020000008004002000000800400200000080040020000000004000001000800400000100080000000010000004002001000000400000100000040020010008004000001000800400000100080040020000008000000001000800400200000000040000000008004000001000800000200000000040000010008000002000000800400200100000000000000008000000000000800000200000080000000010008000000001000800000000000080040000010008000002000000800400000100000040020010008004002001000800400000100000040000010008004002000000800000000000000040020000000004000000000000400000100080040000010000004000000000800000000100000000020010008004002001000000000000000080040000010000000000001000800000000000080000000010008004002000000800000200100000000020010000000000000000000400000000080000000000000000000001000000400000000080040020010000004002000)
    (b_u := 0) (b_l := 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₂ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_479_5737 {m : ℕ}
    (_h₁ : nontrivialCycleLengths 479 = {m})
    (h₂ : nontrivialCycleLengths (479 * 5737) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 239) (d := 13) (G := 0x1000000000000000080000000000000000002001)
    (p := (479 * 5737)) (N := (479 * 5737)) (m := m)
    (e := 1844308000812509738604694677184674859945181520746992649396248644355553)
    (alpha := 0x100000000000010000004002000000000000000100080000020010000000002001000800000000000000040020010000004002001000800000000100000040000000000000000001000800400200000000000000000000004000001000000400000000000040000010008004000000000000400000100000040000010000000002000000000000000000080040000010008004000000000800400200100000000000010008000002001000800000000000080000000000000004000001000000000200100000040020000000004000000000000000000100080000020000008000002000000000000200100080000020010000000002000000800400200100080040020000000004000000000000000000000080000020000000004002000000000400200100000000020010008000002001000800400000100000040020010000000000001000800400000100080000020000000004000001000800400000000000000000010008004002001000000000000100000000000010000000002001)
    (gamma := 0x400000000000040000000008004000001000000000000100080000000010000004000001000800000000000080040000010008004002001000000400000100080000000000000000000000000000000000100000000020010008004000001000000000000100080040000010000004000001000800400000000080040020000008000000001000000000000000080000020010008000000000000000000200100080040020000000000000000000000400200100080040020010000000002000000000400200100080000020010000004002000000800000200000000040020010008004002001000000400000100080000000010000004000000000800000200100000040020010008000002000000000000000100080040000000008004002001000000400200000080000000000000000002000000000400000100000040020000000000002001000000400200000000040000000008000000000000000000200100080040020010000000000000000800000000100080040020000000004000001)
    (b_u := 2) (b_l := 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₂ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_479_176383 {m : ℕ}
    (_h₁ : nontrivialCycleLengths 479 = {m})
    (h₂ : nontrivialCycleLengths (479 * 176383) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 239) (d := 13) (G := 0x1000000000000000080000000000000000002001)
    (p := (479 * 176383)) (N := (479 * 176383)) (m := m)
    (e := 1844308000812509738604694677184674859945181520746992649396248644355553)
    (alpha := 0x4000000000800400000100080000000010000000000000000000400200000080000000010008000002000000000000000000080040020000000000002001000800000200100000040000000000004000000000800400200100000000000010000000000001000800400000000000000020010008000002000000000400200000080000020010008000000000000000000000100080000000000008004002001000000400200000000000000000008004000001000800000000000080000020010000000000000000000000000100000000000010000000002000000800000200000000040020010008004002000000000000200100000000020000000000002001000000400200100000040020000008000000000000800400000100000040020010008000002000000000000000100080040020010000004000001000000000000100080040020010000004002000000800400200100000040000000008000000001000800000000100000040020010000000002000)
    (gamma := 0x200100000040000000000004000001000000000000000080000000010000000002000000800400000000000040020000000000000000000800400200100080040000000008000000000000800000200100000040020010000004002001000000400200000000040000010000000002000000000400000100000040020010008000000000000800400200100080000000000008000000000000000400000100000040000010008000002001000800400000000000040000010008000002000000800000200000000000020010008004000000000000400200000080040020000000000002001000000000200000000040020010008000000000000800400200100080040020010000004000001000000000200000080000000000000004000001000000000000000080040000000000004000000000000400000000080000020000000000000000000000400200000080040000010008004000001000000400000100080000020000008000000000000000000200000080000020000000000002000)
    (b_u := 0) (b_l := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₂ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_479_134000609 {m : ℕ}
    (_h₁ : nontrivialCycleLengths 479 = {m})
    (h₂ : nontrivialCycleLengths (479 * 134000609) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 239) (d := 13) (G := 0x1000000000000000080000000000000000002001)
    (p := (479 * 134000609)) (N := (479 * 134000609)) (m := m)
    (e := 1844308000812509738604694677184674859945181520746992649396248644355553)
    (alpha := 0x400200000080040000000000004002001000800400200100000040000010000000000000000000400200100000000020010008004002001000000000000100080000000010000004000000000800400200100080040000000008000002001000000400200100080040020000008004002000000000400000100080000020000000000000001000800000200000000000020000000000000000000800400000100000040000010000004002000000800000200100000040020000008000002001000800400000100080000020000000000002001000000000200000080040000000008000000001000800000200100000000020010008004000001000800400000000000040000000008000002001000000400000100080000000010000004002001000000000000100080040000000000004002001000800400200000080040020000008000000001000000400000100000040000000008004000000000000000200000000000020010000000000001000000400200100000000000010008000002001)
    (gamma := 0x400200100080040020010008004000000000000000000000080000020010000004000000000000400000100080040020000008000000001000800400200100080000000000000004002001000000400000000080040000010000000002000000000000200000080000000000000004000000000000000200100000040000000000004002000000000400200000080000000010000004000000000000400000100080000020010000000000000000800400000000080040020000008004000000000000400200000080040020000000000000001000800000000100080000000010000000000001000000000200000080040020010008004000001000000400200100080040000000000004002001000000000200000000040000000008004000001000000400200100000000020010000000000001000000000000000000040000000008000002001000000000000100080040020000008004000001000800400200100000040000000000000000000000000400200000080000000010000004002000)
    (b_u := 0) (b_l := 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₂ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_479_7110008717824458123105014279253754096863768062879 {m : ℕ}
    (_h₁ : nontrivialCycleLengths 479 = {m})
    (h₂ : nontrivialCycleLengths (479 * 7110008717824458123105014279253754096863768062879) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 239) (d := 13) (G := 0x1000000000000000080000000000000000002001)
    (p := (479 * 7110008717824458123105014279253754096863768062879)) (N := (479 * 7110008717824458123105014279253754096863768062879)) (m := m)
    (e := 1844308000812509738604694677184674859945181520746992649396248644355553)
    (alpha := 0x100080040000000008000002001000800400000000080040000000008004000000000000000200000080000000010000000000000000800400000100080000020010008004000001000000000200000080000000000008000000000000000000000000000040020010008004000000000800400200000000000020010008004002000000000400000100080040000000000000002001000000400200100080040020000008004000001000800000000100080000000010000004002000000800400200100080000020010008000002001000000400000000080040000010008004000000000000400000100080040020010008000002000000000000000100000000000000000004000000000800400000000080000020010008004002001000000400000100000040000010000000000000000000000000100080040000010000000002001000000400200100000040000010008000002001000800400000000080040020010000000000000000000400000100000000000010000000000000)
    (gamma := 0x200000080040020000008004000001000800000000000080040000000000004000001000000000000100000000000010000000000001000000400000100000040000000000004002000000800400200100080040020000008000000000000800000200100000040020010008000000001000800000200000080040000010008000002001000000400200100080040000010008000002000000000000000000000000020010008000002001000000000000100080000020000008004000001000800400200100000040000010008000000001000000400200000000040000000008004002001000800400000000000040000010008004000001000800400200000000000020010008004000000000000000200100080000020000000000002000000000400000100000040020010008004002001000800000000000080040000000008000000001000800000200100080000000000008004000001000800400000100080040020010000004002000000000400200000000000000010000004000000)
    (b_u := 0) (b_l := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₂ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_487_16753783618801 {m : ℕ}
    (_h₁ : nontrivialCycleLengths 487 = {m})
    (h₂ : nontrivialCycleLengths (487 * 16753783618801) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 243) (d := 9) (G := 0x100000000020000000000002001)
    (p := (487 * 16753783618801)) (N := (487 * 16753783618801)) (m := m)
    (e := 2019253788318153519523768572277621160945695882143564523567549944334422601)
    (alpha := 0x4000001000000400200100080000000010000000002001000800000000100080000020010008000002000000000000000000080000000000000000002001000800400000100000000020000000004002000000800000000100080040020010000000002001000000400200000000040020010000000002000000000400000100080000000000000000002000000000000200100080000020000000000002000000000400000100080000020000008000000001000800400000100000000000000008000000001000800400000100080040020010000004002001000000400000000000040000000000004002001000000000200000080040020010008004002000000000000200100080040020010008004000000000000000200000000000000010000004000001000800000200100080000000010008004000001000800000000100080040000010000000000000000800400000100000040000000000004002001000800400000100000000000000000000002000000000400000000000000000010000000000000)
    (gamma := 0x4000000000000400200000000040000010008000002000000800000000100080000000010000000002001000000000200000000040000000000000000000000800400000100000000020000000000002001000000400200000000040000010000004002000000000400000000000040000000000004000001000000400000000080040020010008000002000000800000200100000040020000008000002000000000000200100080000020010008000000001000800000200100000040000000000004000001000800400000000000040020010008004000000000000000000100000040000010008004000001000800400200000000040020000000000000001000800400000000000000020010008000002001000000000200100000040000010008000002001000000400200000000040020010000004000001000800000000100000040020010000000000001000800000000000000040020010000000000001000800000000000000040000000000004002000000800000200000000000020010000004000000)
    (b_u := 0) (b_l := 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₂ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_487_192971705688577 {m : ℕ}
    (_h₁ : nontrivialCycleLengths 487 = {m})
    (h₂ : nontrivialCycleLengths (487 * 192971705688577) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 243) (d := 9) (G := 0x100000000020000000000002001)
    (p := (487 * 192971705688577)) (N := (487 * 192971705688577)) (m := m)
    (e := 2019253788318153519523768572277621160945695882143564523567549944334422601)
    (alpha := 0x1000000400000100000040020010008004002001000000400200100080040020010000000000000000800000000100080000020000008004000001000000000000000000040020010008000002000000000400000100000040020000000000002001000800400200000080000020010008004000001000000400000100000000000000000000002000000800400200000080040020000000000002001000000000200000000040000010008004002000000800000200100000000000000000004002001000000400000100080000020010000000000000000800000000000080000020000000000000001000000400000100080000020000000000002001000800000200100000000000000000000002001000000000200100080040020010000004002001000000400000000080000000010008000000001000800400000000080040000000000004002000000800000000100000000020010000000000000000000400200000080040000010000000000000000800400000000080040000000008000002001)
    (gamma := 0x2000000000000000100080040020010008004000001000800000200100000000020000000004002000000000000200000080000020000008004002001000800000200000080000020010008004002000000000000000100080040020000000004000001000800000000100080040020000000000002000000000400200100000040000010000004000000000800400200000000000020000008004000001000800400000000080040000010000000002001000800400200100000040020000008000000001000800400200100000040020000008004002000000000000200100000000000000000000002000000800000000000000040000010008004000000000000400200000000040020010000004002001000800400000100080000020000008000002001000800400200000080040020010008000002001000000000000100000000000000008000002001000800000000100000000020010008000000001000800400200100000000020010000004002000000800400200100000040020010000004000000)
    (b_u := 0) (b_l := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₂ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_487_3712990163251158343 {m : ℕ}
    (_h₁ : nontrivialCycleLengths 487 = {m})
    (h₂ : nontrivialCycleLengths (487 * 3712990163251158343) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 243) (d := 9) (G := 0x100000000020000000000002001)
    (p := (487 * 3712990163251158343)) (N := (487 * 3712990163251158343)) (m := m)
    (e := 2019253788318153519523768572277621160945695882143564523567549944334422601)
    (alpha := 0x400000100080040020000000004000001000000000200000000000020010008000002001000800000000000080000020000008004002001000000400200100080000020010008000000001000800000200100000000000010000004002001000000000200100080000000010000004002001000000000200000080000020000000004000000000000000000100080040000000000004000000000800000200100000040000010000000002000000800400200100080000020000008000000000000000400000100080040020010008000000001000000400000000000040000000008004002001000800000200000000040020000000004000000000800000200000080040020010000004000001000800000200000000000020010008000002000000800400200000000040000000008004002000000800000000100080000020010000000000000000000400200000000040000000008004000000000800000000100000040000010000000000001000800400200100080000000000008004000001)
    (gamma := 0x4000001000000400000000080040020010000004002001000800400200100000040000000008004000000000000400200000000040020000008000000000000800000000100080040000010000004000001000000000200100080000020010008004002000000800000000100000040020010000004002000000800400200000080000000000008004002000000800400000000080000020010008004000000000800400200000000040000010008000000000000000400200000080000000010000004000000000800000000100080040000010000004002000000800400000100000040020010000000002000000000400200100000000000010000004002000000800000200100000040000000008000000001000800400200000000040000000000000000000000800000000000000000020010008004000000000000400000000000000020010000004002000000000000000000080040000010000000000001000000400000100080000020010008000000001000800400200100000000020000000004000001)
    (b_u := 2) (b_l := 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₂ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_503_54217 {m : ℕ}
    (_h₁ : nontrivialCycleLengths 503 = {m})
    (h₂ : nontrivialCycleLengths (503 * 54217) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 251) (d := 8) (G := 0x80000000010000004000001)
    (p := (503 * 54217)) (N := (503 * 54217)) (m := m)
    (e := 7193842522199067807130404138213711969015282347517430668455366799696392249)
    (alpha := 0x80000020010008000002000000000400000000080000000000008000002001000800000200100080000000010000004000001000800400200000000000020010000000002001000800000000000080000020010008004000001000000000200000080000020010000000000000000800400000000000000000010000004000000000800000200000000040020000008004002000000800000000000080000020000008004002000000800400000100000040000010000000002001000000000000000080000020000000004000000000000400000000080000000000008004002001000000400000100000040000010000004002000000800400000000080040020000000004000001000800400000100000040020010000000002001000000000200100080000000010000000002000000800400000000080040000010008004002001000000000200100000040000010008004002001000000000200100000040020000000004000000000800400200100000000020010000004002001000800400000000080040020000008004002001)
    (gamma := 0x100000000020000008000000001000000400200000080040000010000000002000000800400000100080000000000008004000000000800400200000000000000000008004000001000000400000100080040020010000004002001000800400200100000040020010000000002000000000400200100080040020000008000000000000800000000000000040020010000000000000000000000000100080040000010008000000001000000400200000000040020000000004000001000800400000100080040020000008000000000000800400000000000040020000008004002001000000000200100080000000000008000000001000800000200100000000000010008000000000000000000000100080000020000008004002000000000400200000080040000010000004000000000800000000000000040000000000004000001000800400200100080000020000008000002001000000000200000000040020010008000000001000800000000100080000000000008000000000000000400000100000040000000008004000001)
    (b_u := 2) (b_l := 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₂ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_503_178230287214063289511 {m : ℕ}
    (_h₁ : nontrivialCycleLengths 503 = {m})
    (h₂ : nontrivialCycleLengths (503 * 178230287214063289511) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 251) (d := 8) (G := 0x80000000010000004000001)
    (p := (503 * 178230287214063289511)) (N := (503 * 178230287214063289511)) (m := m)
    (e := 7193842522199067807130404138213711969015282347517430668455366799696392249)
    (alpha := 0x200000080000020000008000000000000000400000000080040020000008004002001000000000200100080000020000000000002001000800400000000080000020000000004002001000800000200100000040020000000004002001000000400200100080040000010000000002001000800000200000080040020000008004002000000000400200100080040000000008000000000000800400200100000000020000008000002001000800000000000000040000010000004000000000000400000000080000000000008000002000000000400000000000000000000000004000001000000400200100000040020000008000002000000800000200000000040020000000000000001000800000200100000040020010008004000000000800000000100080040020010008004000000000800000000100080040000000008004002001000000400200100000000000000000000002000000800000000100080000020010008000002000000000000000100000000000010008004002000000800000200000000040020000008000000001)
    (gamma := 0x400200100080040020010000004002001000000000200100000000020000000000002001000000000200000000000000000000000000001000800400000100080000020010000004002000000000400200100000040000010008004002001000000400200100000040020000008000002000000800000200100000040000000008000002000000000400200000080000020010000004002001000000400000000080000020000008000000000000000400000000000000000010008004000001000800000000000080040020010000004000000000000000000100000040000010008004000001000800000200000080040020010008000000001000800000000000000000000000008004002000000000000200100080000000000008004002001000000000000000080000000000000000000001000800400200000080000020010000000002000000000400200000080000020010008004002000000000400000000000040020010000004000001000000400000100080040020000000004002000000800000200000000000000000000004000001)
    (b_u := 2) (b_l := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₂ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_503_61676882198695257501367 {m : ℕ}
    (_h₁ : nontrivialCycleLengths 503 = {m})
    (h₂ : nontrivialCycleLengths (503 * 61676882198695257501367) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 251) (d := 8) (G := 0x80000000010000004000001)
    (p := (503 * 61676882198695257501367)) (N := (503 * 61676882198695257501367)) (m := m)
    (e := 7193842522199067807130404138213711969015282347517430668455366799696392249)
    (alpha := 0x400000000000000000010008004000001000000400200100080040020000008000000000000000000200100080000020010000004002001000000000200000000000020000008000002001000000000200100080000000010000000000001000000400200000080040000000000000002000000000000200000080000000000008004002000000000000000000080000020010008000002001000800400200000000000020000000000000001000800400000000080000020000008000002000000000400200000080000000010000004000000000000000000100080000020010008000002001000800400200100080000000010008000002001000000000000100000000000000008004000001000800400000100080040020010008000000000000800000200100080000000000000004000001000000000200100080000000010000004000001000800400200100080040000010000000002000000800000000100080000000010000000002001000800400200000000000020000008004002000000000400000100000000000000008004000001)
    (gamma := 0x400200100000040000000000000000001000800000000100080000020010000000002001000800400000100000000020010000004000000000800000200000080000000000008000000001000800000000100000040000000000004002001000000000200100080000000000008004000000000000000000100000040000010008004002001000800000000000080040000000008004000001000800400200000000000000000000004000001000800000200000080000020010000004000001000800400000000080000000000000004002000000800000200100000000000000008004000000000000000000000000040000010008000002000000800000200100080040000010008000002001000000000200100000040000000000004002001000000000000100000000000000008000000000000000400200000000040000010000004000000000000400000000080040020010008004002001000800000000100000040020010008000002001000000400000100000040020000008004002001000000400000100000040020010008000002000)
    (b_u := 0) (b_l := 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₂ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_503_12070396178249893039969681 {m : ℕ}
    (_h₁ : nontrivialCycleLengths 503 = {m})
    (h₂ : nontrivialCycleLengths (503 * 12070396178249893039969681) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 251) (d := 8) (G := 0x80000000010000004000001)
    (p := (503 * 12070396178249893039969681)) (N := (503 * 12070396178249893039969681)) (m := m)
    (e := 7193842522199067807130404138213711969015282347517430668455366799696392249)
    (alpha := 0x200100000040000010008000002001000800400200100000040020010000000000001000000000200100080040020010008004002001000000000000100000000000000000000000000000000400000000000000020000008000002000000800000000100080040020000000000002000000000400000100080040020010000000000001000000000200100080040000010008000002001000000400000100080000000000008000002000000800400000000080040020000000004000001000800000200100080000020010000004002001000800000200100000040020010008004000001000000000000100080040020000000000000000000800000000100000040020010000000002000000800400000100000040000000008004002001000800400000000080000020000000000002000000000000200100000040020000008004000000000800400200000080000000010000004002000000800000000100000000000000000004000001000000400200000000040000010008004002001000000400200100080000020000000004002000)
    (gamma := 0x400200100080000020000008004002000000800400000100080000000010008000002001000800000000100000000020010000000000001000000000200100080000020010008004000001000000000000000000040000000000004000000000000400200100080000000010000004002000000000400000000000040000000000000002000000800000200000000000000000008004000001000000000200100000040000000000000002001000800400000100000000000000008004000001000000000000100080040000000008000000000000000400000000080000020010000004002000000800000000000000000020000000000002000000800400000100080000000010008000002000000000000000000080040020010000000000001000000000200100080040020010008000000001000800000000100080000020010008004002000000800000000000080000020010008000002000000000400000000080040020000008004002000000800000200100080040000010008000002001000800400000100080040000000000004002001)
    (b_u := 1) (b_l := 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₂ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_599_9341359 {m : ℕ}
    (_h₁ : nontrivialCycleLengths 599 = {m})
    (h₂ : nontrivialCycleLengths (599 * 9341359) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 299) (d := 12) (G := 0x800000000000000040000010000000000001)
    (p := (599 * 9341359)) (N := (599 * 9341359)) (m := m)
    (e := 21670595492920064747536656259674235755866685038999321815278089886748737231524858576419121)
    (alpha := 0x400000000080040000010000004000000000000400000000000040000000000004000000000000000200100080000020010000000000000000800000000100000040000010000000000000000800400000100000040000010008004002001000800000000000080000000000000004002001000000400200100080000020010008004002000000800000200100080000000010000000000001000800000200100080000000000000000000000000800400200000080000000000000004000001000000400200100080040000000008004002000000000000200100080000000010008004000000000000400000000080000020010008004000000000000000200100000000020000008000000000000800000200100080000020000000000002000000000000000100080040020010008004000001000800000200100080000000010008000002001000800000000100080000020010008004002000000800000200100080000000010008000002001000000400200100080000020000000004000000000800400000000000040020010008000002001000000000200000080040000010008000002001000800400200000080000000010008004002000000000000200100080040020000000000000000000000400200100000040020010008000000001)
    (gamma := 0x400200100000040020010008000000000000800400000100000040000000008000002000000000000000000080000020000008004000001000000400000100000040000000008004000001000000000000000080040020010000000002001000000400000100000000020010000004000001000000400000000000000020000008000002001000800400200100080000020000000004000001000800000200100000040020010008000000000000000400000100000040000010008000002001000800000000000080040020010008000000000000000400000100080000000000008004000000000000400000000000000020010008000000001000800400200000080040020000000004002001000000000000100080040000000008004000001000000400200000080000000010000004002000000800000000000000000020010000000000000000000000200100080040020010008000002001000800000000100080000000000000004000001000000000200000080040020010008004000000000800000200000000040000000008000002001000000000200100000000000010000004000001000000400000100080040000010008000002000000000000200100080040000000000004002001000800400200000000040020000008004002001)
    (b_u := 1) (b_l := 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₂ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_599_14718679249 {m : ℕ}
    (_h₁ : nontrivialCycleLengths 599 = {m})
    (h₂ : nontrivialCycleLengths (599 * 14718679249) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 299) (d := 12) (G := 0x800000000000000040000010000000000001)
    (p := (599 * 14718679249)) (N := (599 * 14718679249)) (m := m)
    (e := 21670595492920064747536656259674235755866685038999321815278089886748737231524858576419121)
    (alpha := 0x100000000020000000004000000000800400200100080000020010008004002000000800000200000000000000000008004000001000800400000000080000000000008000000000000800000200000000000020010000000002001000800000200000080040020010008000002000000000000000100000000000010000004002000000000000200100000040000000008004000000000000400000100000040020000008000002001000800000200100080000020000000000002000000800400200100080000020010008000000000000000400200100000000000000000004002001000800400200000080000020000008000000001000800000200100000040000000008004002000000800000200000000040020010008004002001000000400000000000000020010008000000000000800000000000000040020010000000000001000800000000100080000020000008000002000000800000000000080000000010000000000000000800400000100000040000010000000000000000800400000000080000020000008000002000000000000000100000000020010008000000000000800000000100080040020000000004000000000000400000000000000020000000000000000000000400000100080000020010000004002000)
    (gamma := 0x400200100000000000000008000000000000000400200100080000020000008004002001000800400200100080040000010008000002000000800000200000080040020000000004000000000000400200100000040000010000004002000000000000000000000040000010008000002001000000400000000000040020010008000000000000000000200000080000020010008004000000000000400000100000000000010000000002000000800000000100000040020010008004002001000000000200000080040020010000000000000000000000200000000040020000000004000001000000000000000080040020010008004002000000800000200000000000020000008004000000000800400200000000040000010000000002000000000000200100000000020010000004002001000800000000000000040020010008004000000000000000000000000040000000008004002001000800000000000080040000000000000000000000800000200100080000000000008000002000000800000200100000040020010000000002000000000400200100080040020000000004002001000800400000000080000000000008004000001000800000000100000040020010000004002000000000400000100080040000010000004002001)
    (b_u := 1) (b_l := 5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₂ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_599_13444476836590589479 {m : ℕ}
    (_h₁ : nontrivialCycleLengths 599 = {m})
    (h₂ : nontrivialCycleLengths (599 * 13444476836590589479) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 299) (d := 12) (G := 0x800000000000000040000010000000000001)
    (p := (599 * 13444476836590589479)) (N := (599 * 13444476836590589479)) (m := m)
    (e := 21670595492920064747536656259674235755866685038999321815278089886748737231524858576419121)
    (alpha := 0x400000100080040020010008004002000000800400200100080000020010008004000000000000000000100080000000000000004000000000800400200000080040020000008004000001000800400000100000040000000000004002000000800000000100000040000000008000000001000000000200100000000020000008000002000000000000000100080040020010008004002001000000000000000000000020000000004000001000000400200000000040000000000000000001000800400200000080040020000000004002001000800400000100080000020010000000000001000000400200100080040020000000000002001000000400200100000040020010008000002000000800400200000000000000000000004000000000800400000000000040020010008004000001000800000200000080000000000000000002001000800400000000080000000010000000002001000000400200000000040000000008000002001000800000200100080040020010008000000001000000000000000000040020010000000000000000800400200100000000020010000004000001000000000000100000040020000008000002001000800400000000080040020000000000000000000000400000100080040020010000000002000)
    (gamma := 0x10000004000000000800000200000080040000000000004002001000800000200100000000020010008004000001000000400200100000000020010008004002000000000000200100080040000010008000002000000000400000100000040020000000000000000000800400000100080040020010008004002000000800000000000000040020010000004000000000800400000000080040000000000000000001000800000000100080000000000008000000001000000000200100000000020000008004000000000000000200100000000020010008000000001000000000200000080000000000000000000000000000000000000080040020000000004000001000800400200000080000020010008004000001000000000000000000040020010000000000000000000000200100000040000000000000002001000800000000100080000020000008000000000000800400200000000040000000000004000000000000400000100000000020000008004002001000800400200100000040020000000004000001000000400000100080000020000000000000001000000400200100000040000010000004000000000000400200100000000000010000004000001000000400200000000040020010000000002000)
    (b_u := 0) (b_l := 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₂ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_599_51441563151591093599 {m : ℕ}
    (h₁ : nontrivialCycleLengths 599 = {m})
    (h₂ : nontrivialCycleLengths (599 * 51441563151591093599) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 299) (d := 12) (G := 0x800000000000000040000010000000000001)
    (p := 599) (N := (599 * 51441563151591093599)) (m := m)
    (e := 21670595492920064747536656259674235755866685038999321815278089886748737231524858576419121)
    (alpha := 0x200100000000020000000004000000000800000000100080000000010000004002000000800000200000080000000000000000002001000000400000000000040000000000004002000000000400000100000040000010000000000000000000400000000080040020010000004002001000000400200000080040020000000000000001000000000000100080000000010000000000000000000400000000000040000010008004000001000000400200000000040000000000004000000000000000000000000000020010000004002001000800000000100000000000010000004000000000800400000000000000020010008004000000000000400000000080040020000008000000001000800000000100080000000010000004002001000800000000000000000000010000004002001000000000000100080000000010008000002000000000000000000080040000010008000002000000800000000100000040000000000004002000000800000200100000040000010000000000000000000400000100080040020010008004002000000000400200100080040000010008000000000000000000000100080040000010000000000001000800000200000000000020010000004000000000800000000100000000020010000004002000)
    (gamma := 0x400000100080000000000008000000001000000000000100080000000010000004000001000000400000000080000000000008004000001000000000000000000000000000008004002001000800400200100000040020010008004002001000000400200100080000020000008000000001000800400000000000040000000000000002000000800400200100000000020000008004000001000000400000100000040020000008004002001000800000200000000000000010008000002000000800000000000000040020010008004000001000800400200000000000000000000004002001000800000000000000040020010000004002000000800000000000000040000010008000002000000000000200000000040020010000000000000000800400000000000000000010000000002001000000400200000080000000000000000002001000000000200000080000020010000000000001000000400000100080000000010008004002001000000000200000000000020010008000002001000800000000000000040000000008004002000000800400200100080040020000008004002001000800400200100080040000000000004000000000800000200100000040020010008000002000000000000000000080000000010000000002001)
    (b_u := 1) (b_l := 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₁ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cycle_599_260242449712509916159 {m : ℕ}
    (_h₁ : nontrivialCycleLengths 599 = {m})
    (h₂ : nontrivialCycleLengths (599 * 260242449712509916159) = {m}) : False := by
  exact contradiction_of_kronecker_witness
    (r := 299) (d := 12) (G := 0x800000000000000040000010000000000001)
    (p := (599 * 260242449712509916159)) (N := (599 * 260242449712509916159)) (m := m)
    (e := 21670595492920064747536656259674235755866685038999321815278089886748737231524858576419121)
    (alpha := 0x80040000010008004000000000800000000000080000020000008004002000000000400000000080040020010000004000001000000400000100000040020010000000000000000800000000100000040020010008000002000000000000000100000000000000000004000000000800400000000080040020010000000000000000000000200000080000000000000004000000000000000200000080040000010008004002001000000000200000000040000000008004002001000000400200000000040000010000000002001000000000200000000000020010008004000001000800400200000000040000010000004002001000800000000000000040000000008004002000000800000200100080040000010008000000000000800000000100000000020010008004002000000800000200000080000000010000000002000000800400200000000000000000008004002001000800400000100000000000010000004000000000000400000000000040000010000004000000000000400200100000040020000000004000000000800000200100000000000010008004002000000000400000000000040020010008000000000000800400000000080000020010000000000001000800400000100000040020000008000002001)
    (gamma := 0x400000000080040020010008000000001000800000200100000040020000000000002000000000400200100080040000000008000000001000800400200100000000000010000000000001000800400200100080040000000000000000001000800000000000000000020010008000002000000800400000000080040000010008004002000000800400200100080040000000008004002000000000400000000000040020000000004002001000800400000100080000020000000004000001000000400000000000040020000008004002000000800400000100080040020010008000002001000000000200100080040000000008004000000000000400000000000000000010008000000001000000400200000080000020010000000000000000000000200100000040000000000000002000000800000000000080000000010008000002001000000000200100080040000010000004000000000000000000100000040000000008000000000000800000200000080040000000000000002001000800400000000000040020010008000002000000000400200100000040000000008000002001000000400200000080000000010000004002000000800400000100080000020010008000002000000000400200100000000020010000000002000)
    (b_u := 0) (b_l := 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.odd_iff.mpr (by decide +kernel)) (Nat.odd_iff.mpr (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h₂ h₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma exclude_311 {q m : ℕ} (hq : q.Prime) (hlt : 311 < q)
    (hd : q ∣ 2 ^ 155 - 1)
    (hmin : ∀ t, 0 < t → t < 155 → ¬ q ∣ 2 ^ t - 1)
    (hp : nontrivialCycleLengths 311 = {m})
    (hu : nontrivialCycleLengths (311 * q) = {m}) : False := by
  have eq : 2 ^ 155 - 1 = 31 * (2147483647 * (31 * (311 * (11471 * (73471 * (4649919401 * (18158209813151))))))) := by decide +kernel
  rw [eq] at hd
  simp only [Nat.Prime.dvd_mul hq] at hd
  rcases hd with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact hmin 5 (by decide) (by decide) (h0.trans (by decide +kernel))
  · exact hmin 31 (by decide) (by decide) (h1.trans (by decide +kernel))
  · exact (not_le_of_gt hlt) ((Nat.le_of_dvd (by decide : 0 < 31) h2).trans (by decide))
  · exact (not_le_of_gt hlt) ((Nat.le_of_dvd (by decide : 0 < 311) h3).trans (by decide))
  · have he : q = 11471 := ((prime_11471).eq_one_or_self_of_dvd q h4).resolve_left hq.ne_one
    subst q
    exact cycle_311_11471 hp hu
  · have he : q = 73471 := ((prime_73471).eq_one_or_self_of_dvd q h5).resolve_left hq.ne_one
    subst q
    exact cycle_311_73471 hp hu
  · have he : q = 4649919401 := ((prime_4649919401).eq_one_or_self_of_dvd q h6).resolve_left hq.ne_one
    subst q
    exact cycle_311_4649919401 hp hu
  · have he : q = 18158209813151 := ((prime_18158209813151).eq_one_or_self_of_dvd q h7).resolve_left hq.ne_one
    subst q
    exact cycle_311_18158209813151 hp hu

private lemma exclude_337 {q m : ℕ} (_hq : q.Prime) (hlt : 337 < q)
    (hd : q ∣ 2 ^ 21 - 1)
    (hmin : ∀ t, 0 < t → t < 21 → ¬ q ∣ 2 ^ t - 1)
    (_hp : nontrivialCycleLengths 337 = {m})
    (_hu : nontrivialCycleLengths (337 * q) = {m}) : False := by
  have eq : 2 ^ 21 - 1 = 7 * (127 * (7 * (337))) := by decide +kernel
  rw [eq] at hd
  simp only [Nat.Prime.dvd_mul _hq] at hd
  rcases hd with h0 | h1 | h2 | h3
  · exact hmin 3 (by decide) (by decide) (h0.trans (by decide +kernel))
  · exact hmin 7 (by decide) (by decide) (h1.trans (by decide +kernel))
  · exact (not_le_of_gt hlt) ((Nat.le_of_dvd (by decide : 0 < 7) h2).trans (by decide))
  · exact (not_le_of_gt hlt) ((Nat.le_of_dvd (by decide : 0 < 337) h3).trans (by decide))

private lemma exclude_359 {q m : ℕ} (hq : q.Prime) (hlt : 359 < q)
    (hd : q ∣ 2 ^ 179 - 1)
    (_hmin : ∀ t, 0 < t → t < 179 → ¬ q ∣ 2 ^ t - 1)
    (hp : nontrivialCycleLengths 359 = {m})
    (hu : nontrivialCycleLengths (359 * q) = {m}) : False := by
  have eq : 2 ^ 179 - 1 = 359 * (1433 * (1489459109360039866456940197095433721664951999121)) := by decide +kernel
  rw [eq] at hd
  simp only [Nat.Prime.dvd_mul hq] at hd
  rcases hd with h0 | h1 | h2
  · exact (not_le_of_gt hlt) ((Nat.le_of_dvd (by decide : 0 < 359) h0).trans (by decide))
  · have he : q = 1433 := ((prime_1433).eq_one_or_self_of_dvd q h1).resolve_left hq.ne_one
    subst q
    exact cycle_359_1433 hp hu
  · have he : q = 1489459109360039866456940197095433721664951999121 := ((prime_1489459109360039866456940197095433721664951999121).eq_one_or_self_of_dvd q h2).resolve_left hq.ne_one
    subst q
    exact cycle_359_1489459109360039866456940197095433721664951999121 hp hu

private lemma exclude_367 {q m : ℕ} (hq : q.Prime) (hlt : 367 < q)
    (hd : q ∣ 2 ^ 183 - 1)
    (hmin : ∀ t, 0 < t → t < 183 → ¬ q ∣ 2 ^ t - 1)
    (hp : nontrivialCycleLengths 367 = {m})
    (hu : nontrivialCycleLengths (367 * q) = {m}) : False := by
  have eq : 2 ^ 183 - 1 = 7 * (2305843009213693951 * (367 * (55633 * (37201708625305146303973352041)))) := by decide +kernel
  rw [eq] at hd
  simp only [Nat.Prime.dvd_mul hq] at hd
  rcases hd with h0 | h1 | h2 | h3 | h4
  · exact hmin 3 (by decide) (by decide) (h0.trans (by decide +kernel))
  · exact hmin 61 (by decide) (by decide) (h1.trans (by decide +kernel))
  · exact (not_le_of_gt hlt) ((Nat.le_of_dvd (by decide : 0 < 367) h2).trans (by decide))
  · have he : q = 55633 := ((prime_55633).eq_one_or_self_of_dvd q h3).resolve_left hq.ne_one
    subst q
    exact cycle_367_55633 hp hu
  · have he : q = 37201708625305146303973352041 := ((prime_37201708625305146303973352041).eq_one_or_self_of_dvd q h4).resolve_left hq.ne_one
    subst q
    exact cycle_367_37201708625305146303973352041 hp hu

private lemma exclude_383 {q m : ℕ} (hq : q.Prime) (hlt : 383 < q)
    (hd : q ∣ 2 ^ 191 - 1)
    (_hmin : ∀ t, 0 < t → t < 191 → ¬ q ∣ 2 ^ t - 1)
    (hp : nontrivialCycleLengths 383 = {m})
    (hu : nontrivialCycleLengths (383 * q) = {m}) : False := by
  have eq : 2 ^ 191 - 1 = 383 * (7068569257 * (39940132241 * (332584516519201 * (87274497124602996457)))) := by decide +kernel
  rw [eq] at hd
  simp only [Nat.Prime.dvd_mul hq] at hd
  rcases hd with h0 | h1 | h2 | h3 | h4
  · exact (not_le_of_gt hlt) ((Nat.le_of_dvd (by decide : 0 < 383) h0).trans (by decide))
  · have he : q = 7068569257 := ((prime_7068569257).eq_one_or_self_of_dvd q h1).resolve_left hq.ne_one
    subst q
    exact cycle_383_7068569257 hp hu
  · have he : q = 39940132241 := ((prime_39940132241).eq_one_or_self_of_dvd q h2).resolve_left hq.ne_one
    subst q
    exact cycle_383_39940132241 hp hu
  · have he : q = 332584516519201 := ((prime_332584516519201).eq_one_or_self_of_dvd q h3).resolve_left hq.ne_one
    subst q
    exact cycle_383_332584516519201 hp hu
  · have he : q = 87274497124602996457 := ((prime_87274497124602996457).eq_one_or_self_of_dvd q h4).resolve_left hq.ne_one
    subst q
    exact cycle_383_87274497124602996457 hp hu

private lemma exclude_431 {q m : ℕ} (hq : q.Prime) (hlt : 431 < q)
    (hd : q ∣ 2 ^ 43 - 1)
    (_hmin : ∀ t, 0 < t → t < 43 → ¬ q ∣ 2 ^ t - 1)
    (hp : nontrivialCycleLengths 431 = {m})
    (hu : nontrivialCycleLengths (431 * q) = {m}) : False := by
  have eq : 2 ^ 43 - 1 = 431 * (9719 * (2099863)) := by decide +kernel
  rw [eq] at hd
  simp only [Nat.Prime.dvd_mul hq] at hd
  rcases hd with h0 | h1 | h2
  · exact (not_le_of_gt hlt) ((Nat.le_of_dvd (by decide : 0 < 431) h0).trans (by decide))
  · have he : q = 9719 := ((prime_9719).eq_one_or_self_of_dvd q h1).resolve_left hq.ne_one
    subst q
    exact cycle_431_9719 hp hu
  · have he : q = 2099863 := ((prime_2099863).eq_one_or_self_of_dvd q h2).resolve_left hq.ne_one
    subst q
    exact cycle_431_2099863 hp hu

private lemma exclude_439 {q m : ℕ} (hq : q.Prime) (hlt : 439 < q)
    (hd : q ∣ 2 ^ 73 - 1)
    (_hmin : ∀ t, 0 < t → t < 73 → ¬ q ∣ 2 ^ t - 1)
    (hp : nontrivialCycleLengths 439 = {m})
    (hu : nontrivialCycleLengths (439 * q) = {m}) : False := by
  have eq : 2 ^ 73 - 1 = 439 * (2298041 * (9361973132609)) := by decide +kernel
  rw [eq] at hd
  simp only [Nat.Prime.dvd_mul hq] at hd
  rcases hd with h0 | h1 | h2
  · exact (not_le_of_gt hlt) ((Nat.le_of_dvd (by decide : 0 < 439) h0).trans (by decide))
  · have he : q = 2298041 := ((prime_2298041).eq_one_or_self_of_dvd q h1).resolve_left hq.ne_one
    subst q
    exact cycle_439_2298041 hp hu
  · have he : q = 9361973132609 := ((prime_9361973132609).eq_one_or_self_of_dvd q h2).resolve_left hq.ne_one
    subst q
    exact cycle_439_9361973132609 hp hu

private lemma exclude_463 {q m : ℕ} (hq : q.Prime) (hlt : 463 < q)
    (hd : q ∣ 2 ^ 231 - 1)
    (hmin : ∀ t, 0 < t → t < 231 → ¬ q ∣ 2 ^ t - 1)
    (hp : nontrivialCycleLengths 463 = {m})
    (hu : nontrivialCycleLengths (463 * q) = {m}) : False := by
  have eq : 2 ^ 231 - 1 = 2097151 * (1227133513 * (581283643249112959 * (463 * (4982397651178256151338302204762057)))) := by decide +kernel
  rw [eq] at hd
  simp only [Nat.Prime.dvd_mul hq] at hd
  rcases hd with h0 | h1 | h2 | h3 | h4
  · exact hmin 21 (by decide) (by decide) (h0.trans (by decide +kernel))
  · exact hmin 33 (by decide) (by decide) (h1.trans (by decide +kernel))
  · exact hmin 77 (by decide) (by decide) (h2.trans (by decide +kernel))
  · exact (not_le_of_gt hlt) ((Nat.le_of_dvd (by decide : 0 < 463) h3).trans (by decide))
  · have he : q = 4982397651178256151338302204762057 := ((prime_4982397651178256151338302204762057).eq_one_or_self_of_dvd q h4).resolve_left hq.ne_one
    subst q
    exact cycle_463_4982397651178256151338302204762057 hp hu

private lemma exclude_479 {q m : ℕ} (hq : q.Prime) (hlt : 479 < q)
    (hd : q ∣ 2 ^ 239 - 1)
    (_hmin : ∀ t, 0 < t → t < 239 → ¬ q ∣ 2 ^ t - 1)
    (hp : nontrivialCycleLengths 479 = {m})
    (hu : nontrivialCycleLengths (479 * q) = {m}) : False := by
  have eq : 2 ^ 239 - 1 = 479 * (1913 * (5737 * (176383 * (134000609 * (7110008717824458123105014279253754096863768062879))))) := by decide +kernel
  rw [eq] at hd
  simp only [Nat.Prime.dvd_mul hq] at hd
  rcases hd with h0 | h1 | h2 | h3 | h4 | h5
  · exact (not_le_of_gt hlt) ((Nat.le_of_dvd (by decide : 0 < 479) h0).trans (by decide))
  · have he : q = 1913 := ((prime_1913).eq_one_or_self_of_dvd q h1).resolve_left hq.ne_one
    subst q
    exact cycle_479_1913 hp hu
  · have he : q = 5737 := ((prime_5737).eq_one_or_self_of_dvd q h2).resolve_left hq.ne_one
    subst q
    exact cycle_479_5737 hp hu
  · have he : q = 176383 := ((prime_176383).eq_one_or_self_of_dvd q h3).resolve_left hq.ne_one
    subst q
    exact cycle_479_176383 hp hu
  · have he : q = 134000609 := ((prime_134000609).eq_one_or_self_of_dvd q h4).resolve_left hq.ne_one
    subst q
    exact cycle_479_134000609 hp hu
  · have he : q = 7110008717824458123105014279253754096863768062879 := ((prime_7110008717824458123105014279253754096863768062879).eq_one_or_self_of_dvd q h5).resolve_left hq.ne_one
    subst q
    exact cycle_479_7110008717824458123105014279253754096863768062879 hp hu

private lemma exclude_487 {q m : ℕ} (hq : q.Prime) (hlt : 487 < q)
    (hd : q ∣ 2 ^ 243 - 1)
    (hmin : ∀ t, 0 < t → t < 243 → ¬ q ∣ 2 ^ t - 1)
    (hp : nontrivialCycleLengths 487 = {m})
    (hu : nontrivialCycleLengths (487 * q) = {m}) : False := by
  have eq : 2 ^ 243 - 1 = 2417851639229258349412351 * (487 * (16753783618801 * (192971705688577 * (3712990163251158343)))) := by decide +kernel
  rw [eq] at hd
  simp only [Nat.Prime.dvd_mul hq] at hd
  rcases hd with h0 | h1 | h2 | h3 | h4
  · exact hmin 81 (by decide) (by decide) (h0.trans (by decide +kernel))
  · exact (not_le_of_gt hlt) ((Nat.le_of_dvd (by decide : 0 < 487) h1).trans (by decide))
  · have he : q = 16753783618801 := ((prime_16753783618801).eq_one_or_self_of_dvd q h2).resolve_left hq.ne_one
    subst q
    exact cycle_487_16753783618801 hp hu
  · have he : q = 192971705688577 := ((prime_192971705688577).eq_one_or_self_of_dvd q h3).resolve_left hq.ne_one
    subst q
    exact cycle_487_192971705688577 hp hu
  · have he : q = 3712990163251158343 := ((prime_3712990163251158343).eq_one_or_self_of_dvd q h4).resolve_left hq.ne_one
    subst q
    exact cycle_487_3712990163251158343 hp hu

private lemma exclude_503 {q m : ℕ} (hq : q.Prime) (hlt : 503 < q)
    (hd : q ∣ 2 ^ 251 - 1)
    (_hmin : ∀ t, 0 < t → t < 251 → ¬ q ∣ 2 ^ t - 1)
    (hp : nontrivialCycleLengths 503 = {m})
    (hu : nontrivialCycleLengths (503 * q) = {m}) : False := by
  have eq : 2 ^ 251 - 1 = 503 * (54217 * (178230287214063289511 * (61676882198695257501367 * (12070396178249893039969681)))) := by decide +kernel
  rw [eq] at hd
  simp only [Nat.Prime.dvd_mul hq] at hd
  rcases hd with h0 | h1 | h2 | h3 | h4
  · exact (not_le_of_gt hlt) ((Nat.le_of_dvd (by decide : 0 < 503) h0).trans (by decide))
  · have he : q = 54217 := ((prime_54217).eq_one_or_self_of_dvd q h1).resolve_left hq.ne_one
    subst q
    exact cycle_503_54217 hp hu
  · have he : q = 178230287214063289511 := ((prime_178230287214063289511).eq_one_or_self_of_dvd q h2).resolve_left hq.ne_one
    subst q
    exact cycle_503_178230287214063289511 hp hu
  · have he : q = 61676882198695257501367 := ((prime_61676882198695257501367).eq_one_or_self_of_dvd q h3).resolve_left hq.ne_one
    subst q
    exact cycle_503_61676882198695257501367 hp hu
  · have he : q = 12070396178249893039969681 := ((prime_12070396178249893039969681).eq_one_or_self_of_dvd q h4).resolve_left hq.ne_one
    subst q
    exact cycle_503_12070396178249893039969681 hp hu

private lemma exclude_599 {q m : ℕ} (hq : q.Prime) (hlt : 599 < q)
    (hd : q ∣ 2 ^ 299 - 1)
    (hmin : ∀ t, 0 < t → t < 299 → ¬ q ∣ 2 ^ t - 1)
    (hp : nontrivialCycleLengths 599 = {m})
    (hu : nontrivialCycleLengths (599 * q) = {m}) : False := by
  have eq : 2 ^ 299 - 1 = 8191 * (8388607 * (599 * (9341359 * (14718679249 * (13444476836590589479 * (51441563151591093599 * (260242449712509916159))))))) := by decide +kernel
  rw [eq] at hd
  simp only [Nat.Prime.dvd_mul hq] at hd
  rcases hd with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact hmin 13 (by decide) (by decide) (h0.trans (by decide +kernel))
  · exact hmin 23 (by decide) (by decide) (h1.trans (by decide +kernel))
  · exact (not_le_of_gt hlt) ((Nat.le_of_dvd (by decide : 0 < 599) h2).trans (by decide))
  · have he : q = 9341359 := ((prime_9341359).eq_one_or_self_of_dvd q h3).resolve_left hq.ne_one
    subst q
    exact cycle_599_9341359 hp hu
  · have he : q = 14718679249 := ((prime_14718679249).eq_one_or_self_of_dvd q h4).resolve_left hq.ne_one
    subst q
    exact cycle_599_14718679249 hp hu
  · have he : q = 13444476836590589479 := ((prime_13444476836590589479).eq_one_or_self_of_dvd q h5).resolve_left hq.ne_one
    subst q
    exact cycle_599_13444476836590589479 hp hu
  · have he : q = 51441563151591093599 := ((prime_51441563151591093599).eq_one_or_self_of_dvd q h6).resolve_left hq.ne_one
    subst q
    exact cycle_599_51441563151591093599 hp hu
  · have he : q = 260242449712509916159 := ((prime_260242449712509916159).eq_one_or_self_of_dvd q h7).resolve_left hq.ne_one
    subst q
    exact cycle_599_260242449712509916159 hp hu

end BinaryOrbit

open BinaryOrbit in
theorem OMA.solution : OMA.R_oeis_a138004_R1_H2_R1_H2_R1.H1 := by
  intro p q r m hlo hle hp hq hpo _ hpq hro hr hd hqd hmin hqmin _ hu _ huu
  rcases pinPR hlo hle hp hpo hro hr hd hmin with
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact exclude_311 hq hpq hqd hqmin hu huu
  · exact exclude_337 hq hpq hqd hqmin hu huu
  · exact exclude_359 hq hpq hqd hqmin hu huu
  · exact exclude_367 hq hpq hqd hqmin hu huu
  · exact exclude_383 hq hpq hqd hqmin hu huu
  · exact exclude_431 hq hpq hqd hqmin hu huu
  · exact exclude_439 hq hpq hqd hqmin hu huu
  · exact exclude_463 hq hpq hqd hqmin hu huu
  · exact exclude_479 hq hpq hqd hqmin hu huu
  · exact exclude_487 hq hpq hqd hqmin hu huu
  · exact exclude_503 hq hpq hqd hqmin hu huu
  · exact exclude_599 hq hpq hqd hqmin hu huu
