import OMAReductions.R_oeis_a364131_R2_H2_R1
import Mathlib

/-!
# A364131. Two paths must contain the same exceptional prime

The factor 3 may be free. If just one odd row can interrupt a path, the
presence of 11 forces it to be 11, and the presence of 29 forces it to be
29. Use a pair of disjoint paths starting at divisors of the same 4^r-1.
This treats all prime r from 5 to 97, and also r equal to 4, 6 or 9.

The remaining cases have two different exceptional rows, or a single row
in {3,11} for m=2u or {5,29} for m=3u, where m=a+1 and all prime divisors
of u exceed 97. In particular the latter two cases allow u=1.

Uses @Air-crypto's product test via the parent reduction. Primality
certificates below use the same Lucas test as the parent. Candidate
factors of 4^r-1 include entries from the Cunningham Project tables.
-/

namespace OMA.R_oeis_a364131_R2_H2_R1_H2_R1
open Finset ArithmeticFunction OMA.R_oeis_a364131_R2_H2_R1

-- Adapted from reductions/mo-379789.R1.H1.R2.lean, lines 68-118.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/34ef76d088f0a8f4c3304342cd3b90f25744bc3c/proofs/Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R2.H3.R3.H4.R1.H1.lean#L33-L41 (via LTS Wiki)
private theorem mem_of_dvd_product {p : ℕ} (hp : p.Prime) (fs : List ℕ)
    (prime : ∀ q∈fs,q.Prime) (dvd : p∣fs.prod) : p∈fs := by
  induction fs with
  | nil => simp [hp.not_dvd_one] at dvd
  | cons q qs ih =>
    rw [List.prod_cons] at dvd
    rcases hp.dvd_mul.mp dvd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (prime q (by simp))).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => prime r (by simp [hr])) h))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/34ef76d088f0a8f4c3304342cd3b90f25744bc3c/reductions/oeis-a144743.R1.H2.R1.lean#L42-L80 (via LTS Wiki)
private theorem pratt (p a fuel : ℕ) (ps : List ℕ) (hp : ∀ q ∈ ps, q.Prime)
    (hprod : p-1 = ps.prod) (hsize : p-1 < 2^fuel) :
    let powMod : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun _ prev e =>
      if e = 0 then 1 else
        let t := prev (e/2)
        (t*t * (if e%2 = 0 then 1 else a)) % p)
    (Nat.cast (powMod fuel (p-1)) : ZMod p) = 1 →
    ps.all (fun q => decide ((Nat.cast (powMod fuel ((p-1)/q)) : ZMod p) ≠ 1)) = true →
    p.Prime := by
  intro powMod hpow hsmall
  have cast_powMod (k e : ℕ) (h : e < 2^k) : (Nat.cast (powMod k e) : ZMod p) = (a : ZMod p)^e := by
    induction k generalizing e with
    | zero =>
      have : e = 0 := by simpa using h
      subst e
      simp [powMod]
    | succ k ih =>
      by_cases he : e = 0
      · subst e
        simp [powMod]
      have h' : e/2 < 2^k := by rw [pow_succ] at h; omega
      have hh := ih (e/2) h'
      have hdecomp := Nat.mod_add_div e 2
      change (((if e = 0 then 1 else
        (powMod k (e/2) * powMod k (e/2) * (if e%2 = 0 then 1 else a)) % p : ℕ) : ZMod p)) = _
      rw [if_neg he, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, hh, ← pow_add]
      by_cases hbit : e%2 = 0
      · simp only [if_pos hbit, Nat.cast_one, mul_one]
        congr 1
        omega
      · simp only [if_neg hbit, ← pow_succ]
        congr 1
        omega
  rw [cast_powMod _ _ hsize] at hpow
  apply lucas_primality p a hpow
  intro q hq hd
  rw [hprod] at hd
  have hqsmall := of_decide_eq_true (List.all_eq_true.mp hsmall q (mem_of_dvd_product hq ps hp hd))
  rwa [cast_powMod _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hsize)] at hqsmall


private lemma all_cons_prime {r : ℕ} {ps : List ℕ} (pr : r.Prime)
    (tail : ∀ q ∈ ps, q.Prime) : ∀ q ∈ r::ps, q.Prime := by
  intro q h
  rcases List.mem_cons.mp h with rfl|h
  · exact pr
  exact tail q h

set_option maxHeartbeats 5000000 in
theorem pair7 : Nat.Prime 7 ∧ Nat.Prime 11 ∧ 7 < 11 ∧
    ∀ k ∈ Ioo 7 11, ¬ k.Prime :=
  consecutive [2,3,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair13 : Nat.Prime 13 ∧ Nat.Prime 17 ∧ 13 < 17 ∧
    ∀ k ∈ Ioo 13 17, ¬ k.Prime :=
  consecutive [2,3,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair17 : Nat.Prime 17 ∧ Nat.Prime 19 ∧ 17 < 19 ∧
    ∀ k ∈ Ioo 17 19, ¬ k.Prime :=
  consecutive [2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair19 : Nat.Prime 19 ∧ Nat.Prime 23 ∧ 19 < 23 ∧
    ∀ k ∈ Ioo 19 23, ¬ k.Prime :=
  consecutive [2,3,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair41 : Nat.Prime 41 ∧ Nat.Prime 43 ∧ 41 < 43 ∧
    ∀ k ∈ Ioo 41 43, ¬ k.Prime :=
  consecutive [2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair43 : Nat.Prime 43 ∧ Nat.Prime 47 ∧ 43 < 47 ∧
    ∀ k ∈ Ioo 43 47, ¬ k.Prime :=
  consecutive [2,3,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair73 : Nat.Prime 73 ∧ Nat.Prime 79 ∧ 73 < 79 ∧
    ∀ k ∈ Ioo 73 79, ¬ k.Prime :=
  consecutive [2,3,2,7,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair107 : Nat.Prime 107 ∧ Nat.Prime 109 ∧ 107 < 109 ∧
    ∀ k ∈ Ioo 107 109, ¬ k.Prime :=
  consecutive [2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair137 : Nat.Prime 137 ∧ Nat.Prime 139 ∧ 137 < 139 ∧
    ∀ k ∈ Ioo 137 139, ¬ k.Prime :=
  consecutive [2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair179 : Nat.Prime 179 ∧ Nat.Prime 181 ∧ 179 < 181 ∧
    ∀ k ∈ Ioo 179 181, ¬ k.Prime :=
  consecutive [2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair191 : Nat.Prime 191 ∧ Nat.Prime 193 ∧ 191 < 193 ∧
    ∀ k ∈ Ioo 191 193, ¬ k.Prime :=
  consecutive [2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair229 : Nat.Prime 229 ∧ Nat.Prime 233 ∧ 229 < 233 ∧
    ∀ k ∈ Ioo 229 233, ¬ k.Prime :=
  consecutive [2,3,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair281 : Nat.Prime 281 ∧ Nat.Prime 283 ∧ 281 < 283 ∧
    ∀ k ∈ Ioo 281 283, ¬ k.Prime :=
  consecutive [2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair293 : Nat.Prime 293 ∧ Nat.Prime 307 ∧ 293 < 307 ∧
    ∀ k ∈ Ioo 293 307, ¬ k.Prime :=
  consecutive [2,5,2,3,2,13,2,7,2,3,2,5,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair367 : Nat.Prime 367 ∧ Nat.Prime 373 ∧ 367 < 373 ∧
    ∀ k ∈ Ioo 367 373, ¬ k.Prime :=
  consecutive [2,3,2,7,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair373 : Nat.Prime 373 ∧ Nat.Prime 379 ∧ 373 < 379 ∧
    ∀ k ∈ Ioo 373 379, ¬ k.Prime :=
  consecutive [2,3,2,13,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair421 : Nat.Prime 421 ∧ Nat.Prime 431 ∧ 421 < 431 ∧
    ∀ k ∈ Ioo 421 431, ¬ k.Prime :=
  consecutive [2,3,2,5,2,7,2,3,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair433 : Nat.Prime 433 ∧ Nat.Prime 439 ∧ 433 < 439 ∧
    ∀ k ∈ Ioo 433 439, ¬ k.Prime :=
  consecutive [2,3,2,19,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair491 : Nat.Prime 491 ∧ Nat.Prime 499 ∧ 491 < 499 ∧
    ∀ k ∈ Ioo 491 499, ¬ k.Prime :=
  consecutive [2,17,2,3,2,7,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair523 : Nat.Prime 523 ∧ Nat.Prime 541 ∧ 523 < 541 ∧
    ∀ k ∈ Ioo 523 541, ¬ k.Prime :=
  consecutive [2,3,2,17,2,23,2,3,2,13,2,5,2,3,2,7,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair617 : Nat.Prime 617 ∧ Nat.Prime 619 ∧ 617 < 619 ∧
    ∀ k ∈ Ioo 617 619, ¬ k.Prime :=
  consecutive [2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair619 : Nat.Prime 619 ∧ Nat.Prime 631 ∧ 619 < 631 ∧
    ∀ k ∈ Ioo 619 631, ¬ k.Prime :=
  consecutive [2,3,2,7,2,5,2,3,2,17,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair659 : Nat.Prime 659 ∧ Nat.Prime 661 ∧ 659 < 661 ∧
    ∀ k ∈ Ioo 659 661, ¬ k.Prime :=
  consecutive [2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair967 : Nat.Prime 967 ∧ Nat.Prime 971 ∧ 967 < 971 ∧
    ∀ k ∈ Ioo 967 971, ¬ k.Prime :=
  consecutive [2,3,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair983 : Nat.Prime 983 ∧ Nat.Prime 991 ∧ 983 < 991 ∧
    ∀ k ∈ Ioo 983 991, ¬ k.Prime :=
  consecutive [2,5,2,3,2,23,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair1201 : Nat.Prime 1201 ∧ Nat.Prime 1213 ∧ 1201 < 1213 ∧
    ∀ k ∈ Ioo 1201 1213, ¬ k.Prime :=
  consecutive [2,3,2,5,2,17,2,3,2,7,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair1721 : Nat.Prime 1721 ∧ Nat.Prime 1723 ∧ 1721 < 1723 ∧
    ∀ k ∈ Ioo 1721 1723, ¬ k.Prime :=
  consecutive [2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair1759 : Nat.Prime 1759 ∧ Nat.Prime 1777 ∧ 1759 < 1777 ∧
    ∀ k ∈ Ioo 1759 1777, ¬ k.Prime :=
  consecutive [2,3,2,41,2,5,2,3,2,29,2,7,2,3,2,5,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair1789 : Nat.Prime 1789 ∧ Nat.Prime 1801 ∧ 1789 < 1801 ∧
    ∀ k ∈ Ioo 1789 1801, ¬ k.Prime :=
  consecutive [2,3,2,11,2,5,2,3,2,7,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair2273 : Nat.Prime 2273 ∧ Nat.Prime 2281 ∧ 2273 < 2281 ∧
    ∀ k ∈ Ioo 2273 2281, ¬ k.Prime :=
  consecutive [2,5,2,3,2,43,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair2423 : Nat.Prime 2423 ∧ Nat.Prime 2437 ∧ 2423 < 2437 ∧
    ∀ k ∈ Ioo 2423 2437, ¬ k.Prime :=
  consecutive [2,5,2,3,2,7,2,11,2,3,2,5,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair2551 : Nat.Prime 2551 ∧ Nat.Prime 2557 ∧ 2551 < 2557 ∧
    ∀ k ∈ Ioo 2551 2557, ¬ k.Prime :=
  consecutive [2,3,2,5,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair2851 : Nat.Prime 2851 ∧ Nat.Prime 2857 ∧ 2851 < 2857 ∧
    ∀ k ∈ Ioo 2851 2857, ¬ k.Prime :=
  consecutive [2,3,2,5,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair3299 : Nat.Prime 3299 ∧ Nat.Prime 3301 ∧ 3299 < 3301 ∧
    ∀ k ∈ Ioo 3299 3301, ¬ k.Prime :=
  consecutive [2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair3929 : Nat.Prime 3929 ∧ Nat.Prime 3931 ∧ 3929 < 3931 ∧
    ∀ k ∈ Ioo 3929 3931, ¬ k.Prime :=
  consecutive [2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair4349 : Nat.Prime 4349 ∧ Nat.Prime 4357 ∧ 4349 < 4357 ∧
    ∀ k ∈ Ioo 4349 4357, ¬ k.Prime :=
  consecutive [2,19,2,3,2,5,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair6197 : Nat.Prime 6197 ∧ Nat.Prime 6199 ∧ 6197 < 6199 ∧
    ∀ k ∈ Ioo 6197 6199, ¬ k.Prime :=
  consecutive [2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair6359 : Nat.Prime 6359 ∧ Nat.Prime 6361 ∧ 6359 < 6361 ∧
    ∀ k ∈ Ioo 6359 6361, ¬ k.Prime :=
  consecutive [2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair6607 : Nat.Prime 6607 ∧ Nat.Prime 6619 ∧ 6607 < 6619 ∧
    ∀ k ∈ Ioo 6607 6619, ¬ k.Prime :=
  consecutive [2,3,2,11,2,17,2,3,2,13,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair6719 : Nat.Prime 6719 ∧ Nat.Prime 6733 ∧ 6719 < 6733 ∧
    ∀ k ∈ Ioo 6719 6733, ¬ k.Prime :=
  consecutive [2,11,2,3,2,5,2,7,2,3,2,53,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair7757 : Nat.Prime 7757 ∧ Nat.Prime 7759 ∧ 7757 < 7759 ∧
    ∀ k ∈ Ioo 7757 7759, ¬ k.Prime :=
  consecutive [2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair8179 : Nat.Prime 8179 ∧ Nat.Prime 8191 ∧ 8179 < 8191 ∧
    ∀ k ∈ Ioo 8179 8191, ¬ k.Prime :=
  consecutive [2,3,2,7,2,5,2,3,2,19,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair9377 : Nat.Prime 9377 ∧ Nat.Prime 9391 ∧ 9377 < 9391 ∧
    ∀ k ∈ Ioo 9377 9391, ¬ k.Prime :=
  consecutive [2,83,2,3,2,11,2,5,2,3,2,41,2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem pair9629 : Nat.Prime 9629 ∧ Nat.Prime 9631 ∧ 9629 < 9631 ∧
    ∀ k ∈ Ioo 9629 9631, ¬ k.Prime :=
  consecutive [2] (by norm_num1) (by norm_num1) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert13339 : Nat.Prime 13339 := by
  apply pratt 13339 2 14 [2,3,3,3,13,19]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert13367 : Nat.Prime 13367 := by
  apply pratt 13367 5 14 [2,41,163]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair13339 : Nat.Prime 13339 ∧ Nat.Prime 13367 ∧ 13339 < 13367 ∧
    ∀ k ∈ Ioo 13339 13367, ¬ k.Prime :=
  consecutive [2,3,2,11,2,5,2,3,2,7,2,13,2,3,2,5,2,19,2,3,2,31,2,7,2,3,2] cert13339 cert13367 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert14389 : Nat.Prime 14389 := by
  apply pratt 14389 2 14 [2,2,3,11,109]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert14401 : Nat.Prime 14401 := by
  apply pratt 14401 11 14 [2,2,2,2,2,2,3,3,5,5]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))))))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair14389 : Nat.Prime 14389 ∧ Nat.Prime 14401 ∧ 14389 < 14401 ∧
    ∀ k ∈ Ioo 14389 14401, ¬ k.Prime :=
  consecutive [2,3,2,37,2,5,2,3,2,7,2] cert14389 cert14401 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert16319 : Nat.Prime 16319 := by
  apply pratt 16319 7 14 [2,41,199]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert16333 : Nat.Prime 16333 := by
  apply pratt 16333 2 14 [2,2,3,1361]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair16319 : Nat.Prime 16319 ∧ Nat.Prime 16333 ∧ 16319 < 16333 ∧
    ∀ k ∈ Ioo 16319 16333, ¬ k.Prime :=
  consecutive [2,19,2,3,2,5,2,29,2,3,2,7,2] cert16319 cert16333 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert37159 : Nat.Prime 37159 := by
  apply pratt 37159 3 16 [2,3,11,563]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert37171 : Nat.Prime 37171 := by
  apply pratt 37171 3 16 [2,3,3,5,7,59]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair37159 : Nat.Prime 37159 ∧ Nat.Prime 37171 ∧ 37159 < 37171 ∧
    ∀ k ∈ Ioo 37159 37171, ¬ k.Prime :=
  consecutive [2,3,2,7,2,5,2,3,2,11,2] cert37159 cert37171 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert43669 : Nat.Prime 43669 := by
  apply pratt 43669 2 16 [2,2,3,3,1213]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert43691 : Nat.Prime 43691 := by
  apply pratt 43691 6 16 [2,5,17,257]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair43669 : Nat.Prime 43669 ∧ Nat.Prime 43691 ∧ 43669 < 43691 ∧
    ∀ k ∈ Ioo 43669 43691, ¬ k.Prime :=
  consecutive [2,3,2,7,2,5,2,3,2,31,2,11,2,3,2,5,2,7,2,3,2] cert43669 cert43691 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert59219 : Nat.Prime 59219 := by
  apply pratt 59219 2 16 [2,29,1021]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert59221 : Nat.Prime 59221 := by
  apply pratt 59221 2 16 [2,2,3,3,5,7,47]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair59219 : Nat.Prime 59219 ∧ Nat.Prime 59221 ∧ 59219 < 59221 ∧
    ∀ k ∈ Ioo 59219 59221, ¬ k.Prime :=
  consecutive [2] cert59219 cert59221 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert35099 : Nat.Prime 35099 := by
  apply pratt 35099 2 16 [2,7,23,109]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert70199 : Nat.Prime 70199 := by
  apply pratt 70199 17 17 [2,35099]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime cert35099 (by simp)))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert70201 : Nat.Prime 70201 := by
  apply pratt 70201 14 17 [2,2,2,3,3,3,5,5,13]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair70199 : Nat.Prime 70199 ∧ Nat.Prime 70201 ∧ 70199 < 70201 ∧
    ∀ k ∈ Ioo 70199 70201, ¬ k.Prime :=
  consecutive [2] cert70199 cert70201 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert86137 : Nat.Prime 86137 := by
  apply pratt 86137 5 17 [2,2,2,3,37,97]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert86143 : Nat.Prime 86143 := by
  apply pratt 86143 3 17 [2,3,7,7,293]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair86137 : Nat.Prime 86137 ∧ Nat.Prime 86143 ∧ 86137 < 86143 ∧
    ∀ k ∈ Ioo 86137 86143, ¬ k.Prime :=
  consecutive [2,3,2,11,2] cert86137 cert86143 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert16937 : Nat.Prime 16937 := by
  apply pratt 16937 3 15 [2,2,2,29,73]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert135497 : Nat.Prime 135497 := by
  apply pratt 135497 3 18 [2,2,2,16937]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime cert16937 (by simp)))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert135511 : Nat.Prime 135511 := by
  apply pratt 135511 3 18 [2,3,5,4517]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair135497 : Nat.Prime 135497 ∧ Nat.Prime 135511 ∧ 135497 < 135511 ∧
    ∀ k ∈ Ioo 135497 135511, ¬ k.Prime :=
  consecutive [2,7,2,3,2,179,2,5,2,3,2,11,2] cert135497 cert135511 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert145399 : Nat.Prime 145399 := by
  apply pratt 145399 6 18 [2,3,11,2203]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert145417 : Nat.Prime 145417 := by
  apply pratt 145417 5 18 [2,2,2,3,73,83]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair145399 : Nat.Prime 145399 ∧ Nat.Prime 145417 ∧ 145399 < 145417 ∧
    ∀ k ∈ Ioo 145399 145417, ¬ k.Prime :=
  consecutive [2,3,2,97,2,5,2,3,2,11,2,7,2,3,2,5,2] cert145399 cert145417 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert31573 : Nat.Prime 31573 := by
  apply pratt 31573 5 15 [2,2,3,3,877]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert189439 : Nat.Prime 189439 := by
  apply pratt 189439 3 18 [2,3,31573]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime cert31573 (by simp))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert189463 : Nat.Prime 189463 := by
  apply pratt 189463 3 18 [2,3,7,13,347]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair189439 : Nat.Prime 189439 ∧ Nat.Prime 189463 ∧ 189439 < 189463 ∧
    ∀ k ∈ Ioo 189439 189463, ¬ k.Prime :=
  consecutive [2,3,2,389,2,5,2,3,2,13,2,23,2,3,2,5,2,29,2,3,2,41,2] cert189439 cert189463 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert19469 : Nat.Prime 19469 := by
  apply pratt 19469 2 15 [2,2,31,157]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert272567 : Nat.Prime 272567 := by
  apply pratt 272567 5 19 [2,7,19469]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime cert19469 (by simp))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert272581 : Nat.Prime 272581 := by
  apply pratt 272581 6 19 [2,2,3,5,7,11,59]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair272567 : Nat.Prime 272567 ∧ Nat.Prime 272581 ∧ 272567 < 272581 ∧
    ∀ k ∈ Ioo 272567 272581, ¬ k.Prime :=
  consecutive [2,11,2,3,2,7,2,5,2,3,2,37,2] cert272567 cert272581 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert14563 : Nat.Prime 14563 := by
  apply pratt 14563 3 14 [2,3,3,809]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert524269 : Nat.Prime 524269 := by
  apply pratt 524269 2 19 [2,2,3,3,14563]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime cert14563 (by simp))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert524287 : Nat.Prime 524287 := by
  apply pratt 524287 3 19 [2,3,3,3,7,19,73]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair524269 : Nat.Prime 524269 ∧ Nat.Prime 524287 ∧ 524269 < 524287 ∧
    ∀ k ∈ Ioo 524269 524287, ¬ k.Prime :=
  consecutive [2,3,2,223,2,5,2,3,2,7,2,269,2,3,2,5,2] cert524269 cert524287 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert554011 : Nat.Prime 554011 := by
  apply pratt 554011 2 20 [2,3,5,59,313]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert554017 : Nat.Prime 554017 := by
  apply pratt 554017 5 20 [2,2,2,2,2,3,29,199]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair554011 : Nat.Prime 554011 ∧ Nat.Prime 554017 ∧ 554011 < 554017 ∧
    ∀ k ∈ Ioo 554011 554017, ¬ k.Prime :=
  consecutive [2,3,2,5,2] cert554011 cert554017 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert20963 : Nat.Prime 20963 := by
  apply pratt 20963 2 15 [2,47,223]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert41927 : Nat.Prime 41927 := by
  apply pratt 41927 5 16 [2,20963]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime cert20963 (by simp)))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert586979 : Nat.Prime 586979 := by
  apply pratt 586979 2 20 [2,7,41927]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime cert41927 (by simp))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert586981 : Nat.Prime 586981 := by
  apply pratt 586981 6 20 [2,2,3,3,3,5,1087]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair586979 : Nat.Prime 586979 ∧ Nat.Prime 586981 ∧ 586979 < 586981 ∧
    ∀ k ∈ Ioo 586979 586981, ¬ k.Prime :=
  consecutive [2] cert586979 cert586981 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert1555231 : Nat.Prime 1555231 := by
  apply pratt 1555231 13 21 [2,3,5,47,1103]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert1555243 : Nat.Prime 1555243 := by
  apply pratt 1555243 2 21 [2,3,13,127,157]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair1555231 : Nat.Prime 1555231 ∧ Nat.Prime 1555243 ∧ 1555231 < 1555243 ∧
    ∀ k ∈ Ioo 1555231 1555243, ¬ k.Prime :=
  consecutive [2,3,2,5,2,23,2,3,2,29,2] cert1555231 cert1555243 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert2541841 : Nat.Prime 2541841 := by
  apply pratt 2541841 19 22 [2,2,2,2,3,5,7,17,89]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert70607 : Nat.Prime 70607 := by
  apply pratt 70607 5 17 [2,43,821]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert2541853 : Nat.Prime 2541853 := by
  apply pratt 2541853 2 22 [2,2,3,3,70607]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime cert70607 (by simp))))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair2541841 : Nat.Prime 2541841 ∧ Nat.Prime 2541853 ∧ 2541841 < 2541853 ∧
    ∀ k ∈ Ioo 2541841 2541853, ¬ k.Prime :=
  consecutive [2,3,2,5,2,7,2,3,2,13,2] cert2541841 cert2541853 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert5168791 : Nat.Prime 5168791 := by
  apply pratt 5168791 21 23 [2,3,3,5,11,23,227]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert5168803 : Nat.Prime 5168803 := by
  apply pratt 5168803 3 23 [2,3,379,2273]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair5168791 : Nat.Prime 5168791 ∧ Nat.Prime 5168803 ∧ 5168791 < 5168803 ∧
    ∀ k ∈ Ioo 5168791 5168803, ¬ k.Prime :=
  consecutive [2,3,2,5,2,1093,2,3,2,11,2] cert5168791 cert5168803 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert7327627 : Nat.Prime 7327627 := by
  apply pratt 7327627 2 23 [2,3,71,103,167]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert7327657 : Nat.Prime 7327657 := by
  apply pratt 7327657 19 23 [2,2,2,3,3,7,7,31,67]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair7327627 : Nat.Prime 7327627 ∧ Nat.Prime 7327657 ∧ 7327627 < 7327657 ∧
    ∀ k ∈ Ioo 7327627 7327657, ¬ k.Prime :=
  consecutive [2,3,2,193,2,29,2,3,2,89,2,11,2,3,2,41,2,5,2,3,2,7,2,101,2,3,2,5,2] cert7327627 cert7327657 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert19597 : Nat.Prime 19597 := by
  apply pratt 19597 2 15 [2,2,3,23,71]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert22301387 : Nat.Prime 22301387 := by
  apply pratt 22301387 2 25 [2,569,19597]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime cert19597 (by simp))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert22301407 : Nat.Prime 22301407 := by
  apply pratt 22301407 5 25 [2,3,3,3,3,29,47,101]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair22301387 : Nat.Prime 22301387 ∧ Nat.Prime 22301407 ∧ 22301387 < 22301407 ∧
    ∀ k ∈ Ioo 22301387 22301407, ¬ k.Prime :=
  consecutive [2,11,2,3,2,53,2,5,2,3,2,17,2,307,2,3,2,5,2] cert22301387 cert22301407 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert38046581 : Nat.Prime 38046581 := by
  apply pratt 38046581 2 26 [2,2,5,11,13,53,251]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert38046583 : Nat.Prime 38046583 := by
  apply pratt 38046583 5 26 [2,3,3,7,37,8161]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair38046581 : Nat.Prime 38046581 ∧ Nat.Prime 38046583 ∧ 38046581 < 38046583 ∧
    ∀ k ∈ Ioo 38046581 38046583, ¬ k.Prime :=
  consecutive [2] cert38046581 cert38046583 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert33151 : Nat.Prime 33151 := by
  apply pratt 33151 3 16 [2,3,5,5,13,17]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert45151663 : Nat.Prime 45151663 := by
  apply pratt 45151663 3 26 [2,3,227,33151]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime cert33151 (by simp)))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert45151681 : Nat.Prime 45151681 := by
  apply pratt 45151681 61 26 [2,2,2,2,2,2,3,5,7,6719]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))))))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair45151663 : Nat.Prime 45151663 ∧ Nat.Prime 45151681 ∧ 45151663 < 45151681 ∧
    ∀ k ∈ Ioo 45151663 45151681, ¬ k.Prime :=
  consecutive [2,3,2,11,2,71,2,3,2,7,2,5,2,3,2,211,2] cert45151663 cert45151681 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert48544117 : Nat.Prime 48544117 := by
  apply pratt 48544117 2 26 [2,2,3,1297,3119]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert17093 : Nat.Prime 17093 := by
  apply pratt 17093 2 15 [2,2,4273]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert48544121 : Nat.Prime 48544121 := by
  apply pratt 48544121 3 26 [2,2,2,5,71,17093]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime cert17093 (by simp)))))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair48544117 : Nat.Prime 48544117 ∧ Nat.Prime 48544121 ∧ 48544117 < 48544121 ∧
    ∀ k ∈ Ioo 48544117 48544121, ¬ k.Prime :=
  consecutive [2,3,2] cert48544117 cert48544121 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert93971 : Nat.Prime 93971 := by
  apply pratt 93971 2 17 [2,5,9397]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert10336811 : Nat.Prime 10336811 := by
  apply pratt 10336811 2 24 [2,5,11,93971]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime cert93971 (by simp)))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert62020867 : Nat.Prime 62020867 := by
  apply pratt 62020867 2 26 [2,3,10336811]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime cert10336811 (by simp))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert62020897 : Nat.Prime 62020897 := by
  apply pratt 62020897 15 26 [2,2,2,2,2,3,7,17,61,89]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))))))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair62020867 : Nat.Prime 62020867 ∧ Nat.Prime 62020897 ∧ 62020867 < 62020897 ∧
    ∀ k ∈ Ioo 62020867 62020897, ¬ k.Prime :=
  consecutive [2,3,2,11,2,73,2,3,2,2179,2,17,2,3,2,19,2,5,2,3,2,7,2,109,2,3,2,5,2] cert62020867 cert62020897 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert275153 : Nat.Prime 275153 := by
  apply pratt 275153 3 19 [2,2,2,2,29,593]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert193707713 : Nat.Prime 193707713 := by
  apply pratt 193707713 5 28 [2,2,2,2,2,2,11,275153]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime cert275153 (by simp)))))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert193707721 : Nat.Prime 193707721 := by
  apply pratt 193707721 59 28 [2,2,2,3,3,3,5,67,2677]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair193707713 : Nat.Prime 193707713 ∧ Nat.Prime 193707721 ∧ 193707713 < 193707721 ∧
    ∀ k ∈ Ioo 193707713 193707721, ¬ k.Prime :=
  consecutive [2,5,2,3,2,3221,2] cert193707713 cert193707721 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert202029701 : Nat.Prime 202029701 := by
  apply pratt 202029701 2 28 [2,2,5,5,17,23,5167]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert60889 : Nat.Prime 60889 := by
  apply pratt 60889 21 16 [2,2,2,3,43,59]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert202029703 : Nat.Prime 202029703 := by
  apply pratt 202029703 3 28 [2,3,7,79,60889]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime cert60889 (by simp))))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair202029701 : Nat.Prime 202029701 ∧ Nat.Prime 202029703 ∧ 202029701 < 202029703 ∧
    ∀ k ∈ Ioo 202029701 202029703, ¬ k.Prime :=
  consecutive [2] cert202029701 cert202029703 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert715827881 : Nat.Prime 715827881 := by
  apply pratt 715827881 3 30 [2,2,2,5,29,43,113,127]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert715827883 : Nat.Prime 715827883 := by
  apply pratt 715827883 5 30 [2,3,7,11,31,151,331]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair715827881 : Nat.Prime 715827881 ∧ Nat.Prime 715827883 ∧ 715827881 < 715827883 ∧
    ∀ k ∈ Ioo 715827881 715827883, ¬ k.Prime :=
  consecutive [2] cert715827881 cert715827883 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert315233339 : Nat.Prime 315233339 := by
  apply pratt 315233339 2 29 [2,7,41,151,3637]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert630466679 : Nat.Prime 630466679 := by
  apply pratt 630466679 13 30 [2,315233339]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime cert315233339 (by simp)))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert11348400223 : Nat.Prime 11348400223 := by
  apply pratt 11348400223 5 34 [2,3,3,630466679]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime cert630466679 (by simp)))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert11348400241 : Nat.Prime 11348400241 := by
  apply pratt 11348400241 14 34 [2,2,2,2,3,3,3,5,37,149,953]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))))))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair11348400223 : Nat.Prime 11348400223 ∧ Nat.Prime 11348400241 ∧ 11348400223 < 11348400241 ∧
    ∀ k ∈ Ioo 11348400223 11348400241, ¬ k.Prime :=
  consecutive [2,3,2,53,2,103,2,3,2,71,2,5,2,3,2,11,2] cert11348400223 cert11348400241 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert67751 : Nat.Prime 67751 := by
  apply pratt 67751 13 17 [2,5,5,5,271]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert18359572487 : Nat.Prime 18359572487 := by
  apply pratt 18359572487 5 35 [2,23,43,137,67751]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime cert67751 (by simp))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert18359572507 : Nat.Prime 18359572507 := by
  apply pratt 18359572507 3 35 [2,3,11,2053,135497]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime cert135497 (by simp))))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair18359572487 : Nat.Prime 18359572487 ∧ Nat.Prime 18359572507 ∧ 18359572487 < 18359572507 ∧
    ∀ k ∈ Ioo 18359572487 18359572507, ¬ k.Prime :=
  consecutive [2,73,2,3,2,1013,2,5,2,3,2,37649,2,17,2,3,2,5,2] cert18359572487 cert18359572507 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert129347 : Nat.Prime 129347 := by
  apply pratt 129347 2 17 [2,7,9239]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert56136599 : Nat.Prime 56136599 := by
  apply pratt 56136599 14 26 [2,7,31,129347]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime cert129347 (by simp)))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert13091840799187 : Nat.Prime 13091840799187 := by
  apply pratt 13091840799187 2 44 [2,3,47,827,56136599]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime cert56136599 (by simp))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert785510447951221 : Nat.Prime 785510447951221 := by
  apply pratt 785510447951221 2 50 [2,2,3,5,13091840799187]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime cert13091840799187 (by simp))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert785510447951269 : Nat.Prime 785510447951269 := by
  apply pratt 785510447951269 2 50 [2,2,3,3,13,43,1297,3119,9649]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair785510447951221 : Nat.Prime 785510447951221 ∧ Nat.Prime 785510447951269 ∧ 785510447951221 < 785510447951269 ∧
    ∀ k ∈ Ioo 785510447951221 785510447951269, ¬ k.Prime :=
  consecutive [2,3,2,5,2,59,2,3,2,1381,2,3169,2,3,2,61,2,23,2,3,2,7,2,5,2,3,2,79,2,11,2,3,2,5,2,7,2,3,2,53,2,193,2,3,2,37,2] cert785510447951221 cert785510447951269 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert18211 : Nat.Prime 18211 := by
  apply pratt 18211 7 15 [2,3,5,607]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert769625451271 : Nat.Prime 769625451271 := by
  apply pratt 769625451271 12 40 [2,3,3,5,13,41,881,18211]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime cert18211 (by simp)))))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert1282196001817487 : Nat.Prime 1282196001817487 := by
  apply pratt 1282196001817487 7 51 [2,7,7,17,769625451271]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime cert769625451271 (by simp))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert44269 : Nat.Prime 44269 := by
  apply pratt 44269 2 16 [2,2,3,7,17,31]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert1282196001817519 : Nat.Prime 1282196001817519 := by
  apply pratt 1282196001817519 3 51 [2,3,467,44269,10336811]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime cert44269 (all_cons_prime cert10336811 (by simp))))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair1282196001817487 : Nat.Prime 1282196001817487 ∧ Nat.Prime 1282196001817519 ∧ 1282196001817487 < 1282196001817519 ∧
    ∀ k ∈ Ioo 1282196001817487 1282196001817519, ¬ k.Prime :=
  consecutive [2,11,2,3,2,7,2,5,2,3,2,47,2,41,2,3,2,5,2,7,2,3,2,11,2,83,2,3,2,57126011,2] cert1282196001817487 cert1282196001817519 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert72994596973 : Nat.Prime 72994596973 := by
  apply pratt 72994596973 5 37 [2,2,3,11,11,29,719,2411]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert3873385293775273 : Nat.Prime 3873385293775273 := by
  apply pratt 3873385293775273 10 52 [2,2,2,3,3,11,67,72994596973]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime cert72994596973 (by simp)))))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert4947403 : Nat.Prime 4947403 := by
  apply pratt 4947403 2 23 [2,3,709,1163]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert18451 : Nat.Prime 18451 := by
  apply pratt 18451 3 15 [2,3,3,5,5,41]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert3873385293775297 : Nat.Prime 3873385293775297 := by
  apply pratt 3873385293775297 5 52 [2,2,2,2,2,2,3,13,17,18451,4947403]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime cert18451 (all_cons_prime cert4947403 (by simp))))))))))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair3873385293775273 : Nat.Prime 3873385293775273 ∧ Nat.Prime 3873385293775297 ∧ 3873385293775273 < 3873385293775297 ∧
    ∀ k ∈ Ioo 3873385293775273 3873385293775297, ¬ k.Prime :=
  consecutive [2,3,2,7,2,17,2,3,2,11,2,5,2,3,2,109,2,7,2,3,2,5,2] cert3873385293775273 cert3873385293775297 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert88801 : Nat.Prime 88801 := by
  apply pratt 88801 7 17 [2,2,2,2,2,3,5,5,37]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp))))))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert888011 : Nat.Prime 888011 := by
  apply pratt 888011 2 20 [2,5,88801]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime cert88801 (by simp))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert1776023 : Nat.Prime 1776023 := by
  apply pratt 1776023 5 21 [2,888011]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime cert888011 (by simp)))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert3552047 : Nat.Prime 3552047 := by
  apply pratt 3552047 5 22 [2,1776023]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime cert1776023 (by simp)))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert94687 : Nat.Prime 94687 := by
  apply pratt 94687 5 17 [2,3,43,367]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert696208635778231 : Nat.Prime 696208635778231 := by
  apply pratt 696208635778231 7 50 [2,3,3,5,23,94687,3552047]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime cert94687 (all_cons_prime cert3552047 (by simp))))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert512409555932778017 : Nat.Prime 512409555932778017 := by
  apply pratt 512409555932778017 3 59 [2,2,2,2,2,23,696208635778231]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime cert696208635778231 (by simp))))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert512409555932778043 : Nat.Prime 512409555932778043 := by
  apply pratt 512409555932778043 3 59 [2,3,7,11,31,151,331,715827881]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime cert715827881 (by simp)))))))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair512409555932778017 : Nat.Prime 512409555932778017 ∧ Nat.Prime 512409555932778043 ∧ 512409555932778017 < 512409555932778043 ∧
    ∀ k ∈ Ioo 512409555932778017 512409555932778043, ¬ k.Prime :=
  consecutive [2,19,2,3,2,13,2,5,2,3,2,1031,2,11,2,3,2,5,2,17,2,3,2,5689,2] cert512409555932778017 cert512409555932778043 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert15790321 : Nat.Prime 15790321 := by
  apply pratt 15790321 19 24 [2,2,2,2,3,3,5,7,13,241]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert2305843009213693921 : Nat.Prime 2305843009213693921 := by
  apply pratt 2305843009213693921 14 61 [2,2,2,2,2,3,5,17,29,43,113,127,15790321]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime cert15790321 (by simp))))))))))))))
  all_goals decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem cert2305843009213693951 : Nat.Prime 2305843009213693951 := by
  apply pratt 2305843009213693951 37 61 [2,3,3,5,5,7,11,13,31,41,61,151,331,1321]
  · exact (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (all_cons_prime (by norm_num1) (by simp)))))))))))))))
  all_goals decide +kernel

set_option maxHeartbeats 5000000 in
theorem pair2305843009213693921 : Nat.Prime 2305843009213693921 ∧ Nat.Prime 2305843009213693951 ∧ 2305843009213693921 < 2305843009213693951 ∧
    ∀ k ∈ Ioo 2305843009213693921 2305843009213693951, ¬ k.Prime :=
  consecutive [2,3,2,5,2,1319,2,3,2,124367,2,71,2,3,2,13,2,11,2,3,2,7,2,5,2,3,2,29,2] cert2305843009213693921 cert2305843009213693951 (by decide) (by decide +kernel)

lemma no_third {S : Finset ℕ} {e : ℕ → ℕ} {b u q : ℕ}
    (pr : ∀ p ∈ S, p.Prime)
    (limit : u ∈ S → e u ≤ 1)
    (pair : u.Prime ∧ q.Prime ∧ u < q ∧ ∀ k ∈ Ioo u q, ¬ k.Prime)
    (q3 : 3 < q) :
    ¬ q^3 ∣ 3^b * ∏ v ∈ S, (Nat.nth Nat.Prime (Nat.primeCounting' v+1))^(2*e v) := by
  intro d
  have pq := pair.2.1
  have hu : u ∈ S := successor_force pr pair q3
    ((dvd_pow_self _ (by decide : (3:ℕ) ≠ 0)).trans d)
  have cp : Nat.Coprime (q^3) (3^b) :=
    ((pq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) q3)).pow_left 3).pow_right b
  have dp := cp.dvd_of_dvd_mul_left d
  have nz (v : ℕ) (hv : v ∈ S) :
      (Nat.nth Nat.Prime (Nat.primeCounting' v+1))^(2*e v) ≠ 0 :=
    pow_ne_zero _ (successor_bounds (pr v hv)).1.ne_zero
  have ge := (pq.pow_dvd_iff_le_factorization (prod_ne_zero_iff.mpr nz)).mp dp
  rw [Nat.factorization_prod_apply nz, sum_eq_single_of_mem u hu] at ge
  · have eq : Nat.nth Nat.Prime (Nat.primeCounting' u+1) = q := by
      have h := successor_bounds pair.1
      have le := h.2.2.2 q pq pair.2.2.1
      exact le.eq_or_lt.resolve_right fun lt => pair.2.2.2 _ (mem_Ioo.mpr ⟨h.2.1,lt⟩) h.1
    rw [eq,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,pq.factorization_self,mul_one] at ge
    have := limit hu
    omega
  intro v hv ne
  apply Nat.factorization_eq_zero_of_not_dvd
  intro div
  have eq := ((Nat.prime_dvd_prime_iff_eq pq (successor_bounds (pr _ hv)).1).mp
    (pq.dvd_of_dvd_pow div)).symm
  exact ne (nth_match pair (pr v hv) eq).symm

-- A position other than P supplies its quadratic factor. Only the bounds
-- on the multiplicities of 5 and 11 are used for the receiving columns.
set_option maxHeartbeats 3200000 in
lemma path_rules {S : Finset ℕ} {e : ℕ → ℕ} {a P : ℕ}
    (pr : ∀ p ∈ S, p.Prime)
    (reg : ∀ p ∈ S, p ≠ P → 3 ∣ 2*e p+1 ∧ (p=5 ∨ p=11 → e p ≤ 1))
    (hd : (4^(a+1)-1)*(∏ p ∈ S, ∑ i ∈ range (2*e p+1), p^i) ∣
      3^(2*a+1) * ∏ v ∈ S, (Nat.nth Nat.Prime (Nat.primeCounting' v+1))^(2*e v)) :
    (∀ {r u q : ℕ}, r ∣ a+1 →
      (u.Prime ∧ q.Prime ∧ u < q ∧ ∀ k ∈ Ioo u q, ¬ k.Prime) →
      3 < q → q ∣ 4^r-1 → u ∈ S) ∧
    (∀ {p u q : ℕ}, p ∈ S → p ≠ P →
      (u.Prime ∧ q.Prime ∧ u < q ∧ ∀ k ∈ Ioo u q, ¬ k.Prime) →
      3 < q → q ∣ p^2+p+1 → u ∈ S) ∧
    (11 ∈ S → P=11) ∧ (29 ∈ S → P=29) := by
  let G (p : ℕ) := ∑ i ∈ range (2*e p+1), p^i
  have edge {p u q : ℕ} (h : p ∈ S) (ne : p ≠ P)
      (pair : u.Prime ∧ q.Prime ∧ u < q ∧ ∀ k ∈ Ioo u q, ¬ k.Prime)
      (l : 3 < q) (d : q ∣ p^2+p+1) : u ∈ S :=
    successor_force (e:=e) (b:=2*a+1) pr pair l
      ((((d.trans (row_dvd (reg p h ne).1)).trans (dvd_prod_of_mem G h)).trans
        (dvd_mul_left _ _)).trans hd)
  have clash {u q : ℕ} (where_u : u=5 ∨ u=11) (ne : u ≠ P)
      (pair : u.Prime ∧ q.Prime ∧ u < q ∧ ∀ k ∈ Ioo u q, ¬ k.Prime)
      (l : 3 < q) (T : Finset ℕ) (sub : T ⊆ S) (off : P ∉ T)
      (mult : q^3 ∣ ∏ p ∈ T, (p^2+p+1)) : False := by
    have cg : (∏ p ∈ T, (p^2+p+1)) ∣ ∏ p ∈ T, G p := by
      apply prod_dvd_prod_of_dvd
      intro p hp
      exact row_dvd (reg p (sub hp) (by rintro rfl; exact off hp)).1
    exact no_third (b:=2*a+1) (e:=e) pr (fun h => (reg u h ne).2 where_u) pair l
      ((((mult.trans cg).trans (prod_dvd_prod_of_subset _ _ G sub)).trans
        (dvd_mul_left _ _)).trans hd)
  have from29 (h29 : 29 ∈ S) (ne : P ≠ 11) (regular : P≠29 ∧ P≠61 ∧ P≠89 ∧
      P≠8009 ∧ P≠6659) : False := by
    have h61 := edge h29 (by omega) pair61 (by decide) (by decide)
    have h89 := edge h61 (by omega) pair89 (by decide) (by decide)
    have h8009 := edge h89 (by omega) pair8009 (by decide) (by decide)
    have h6659 := edge h8009 (by omega) pair6659 (by decide) (by decide)
    refine clash (Or.inr rfl) (Ne.symm ne) pair11 (by decide) {29,61,6659} ?_ ?_ ?_
    · intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> assumption
    · simp only [mem_insert,mem_singleton]; omega
    · decide +kernel
  have pin11 (h11 : 11 ∈ S) : P=11 := by
    by_contra ne
    by_cases special : P=17 ∨ P=293 ∨ P=86137 ∨ P=137
    · have h5 := edge h11 (Ne.symm ne) pair5 (by decide) (by decide)
      have h29 := edge h5 (by omega) pair29 (by decide) (by decide)
      exact from29 h29 ne (by omega)
    have h17 := edge h11 (Ne.symm ne) pair17 (by decide) (by decide)
    have h293 := edge h17 (by omega) pair293 (by decide) (by decide)
    have h86137 := edge h293 (by omega) pair86137 (by decide) (by decide)
    have h137 := edge h86137 (by omega) pair137 (by decide) (by decide)
    by_cases five : P=5
    · have h31 := edge h137 (by omega) pair31 (by decide) (by decide)
      have h317 := edge h31 (by omega) pair317 (by decide) (by decide)
      have h14389 := edge h317 (by omega) pair14389 (by decide) (by decide)
      have h29 := edge h14389 (by omega) pair29 (by decide) (by decide)
      exact from29 h29 ne (by omega)
    refine clash (Or.inl rfl) (Ne.symm five) pair5 (by decide) {11,86137,137} ?_ ?_ ?_
    · intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> assumption
    · simp only [mem_insert,mem_singleton]; omega
    · decide +kernel
  have pin29 (h29 : 29 ∈ S) : P=29 := by
    by_contra ne
    have eleven := pin11 (edge h29 (Ne.symm ne) pair11 (by decide) (by decide))
    have h61 := edge h29 (Ne.symm ne) pair61 (by decide) (by decide)
    have h89 := edge h61 (by omega) pair89 (by decide) (by decide)
    have h8009 := edge h89 (by omega) pair8009 (by decide) (by decide)
    have h6659 := edge h8009 (by omega) pair6659 (by decide) (by decide)
    have h9629 := edge h8009 (by omega) pair9629 (by decide) (by decide)
    have h73 := edge h6659 (by omega) pair73 (by decide) (by decide)
    have h1789 := edge h73 (by omega) pair1789 (by decide) (by decide)
    refine clash (u:=5) (Or.inl rfl) (by omega) pair5 (by decide) {6659,9629,1789} ?_ ?_ ?_
    · intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> assumption
    · simp only [mem_insert,mem_singleton]; omega
    · decide +kernel
  refine ⟨?_,@edge,pin11,pin29⟩
  intro r u q dr pair l d
  exact successor_force (e:=e) (b:=2*a+1) pr pair l
    (((d.trans (Nat.pow_sub_one_dvd_pow_sub_one 4 dr)).trans (dvd_mul_right _ _)).trans hd)

lemma separated_lists {x : ℕ} {a b : List ℕ} (ha : x ∈ a) (hb : x ∈ b)
    (sep : (a.all fun t => decide (t ∉ b)) = true) : False :=
  (of_decide_eq_true (List.all_eq_true.mp sep x ha)) hb

lemma along_path {S : Finset ℕ} {P p u q : ℕ} {xs : List ℕ}
    (next : ∀ {v w t : ℕ}, v ∈ S → v ≠ P →
      (w.Prime ∧ t.Prime ∧ w < t ∧ ∀ k ∈ Ioo w t, ¬ k.Prime) →
      3 < t → t ∣ v^2+v+1 → w ∈ S)
    (tail : u ∈ S → P ∈ xs)
    (pair : u.Prime ∧ q.Prime ∧ u < q ∧ ∀ k ∈ Ioo u q, ¬ k.Prime)
    (lt : 3 < q) (d : q ∣ p^2+p+1) : p ∈ S → P ∈ p::xs := by
  intro hp
  by_cases e : p=P
  · exact List.mem_cons.mpr (Or.inl e.symm)
  exact List.mem_cons.mpr (Or.inr (tail (next hp e pair lt d)))

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
lemma path_obstructions {S : Finset ℕ} {e : ℕ → ℕ} {a P : ℕ}
    (pr : ∀ p ∈ S, p.Prime)
    (reg : ∀ p ∈ S, p ≠ P → 3 ∣ 2*e p+1 ∧ (p=5 ∨ p=11 → e p ≤ 1))
    (hd : (4^(a+1)-1)*(∏ p ∈ S, ∑ i ∈ range (2*e p+1), p^i) ∣
      3^(2*a+1) * ∏ v ∈ S, (Nat.nth Nat.Prime (Nat.primeCounting' v+1))^(2*e v)) :
    (2 ∣ a+1 → 3 ∈ S ∧ (P=3 ∨ P=11)) ∧
    (3 ∣ a+1 → 5 ∈ S ∧ (P=5 ∨ P=29)) ∧
    ∀ r ∈ ([4,5,6,7,9,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97] : List ℕ), ¬ r ∣ a+1 := by
  obtain ⟨seed,edge,pin11,pin29⟩ := path_rules pr reg hd
  have last11 (h : 11 ∈ S) : P ∈ ([11] : List ℕ) := List.mem_singleton.mpr (pin11 h)
  have last29 (h : 29 ∈ S) : P ∈ ([29] : List ℕ) := List.mem_singleton.mpr (pin29 h)
  refine ⟨?_,?_,?_⟩
  · intro dr
    have h3 := seed dr pair3 (by decide) (by decide)
    exact ⟨h3,or_iff_not_imp_left.mpr fun ne =>
      pin11 (edge h3 (Ne.symm ne) pair11 (by decide) (by decide))⟩
  · intro dr
    have h5 := seed dr pair5 (by decide) (by decide)
    exact ⟨h5,or_iff_not_imp_left.mpr fun ne =>
      pin29 (edge h5 (Ne.symm ne) pair29 (by decide) (by decide))⟩
  intro r hr dr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · -- divisor 4
    have left := (along_path (p:=3) (@edge) last11 pair11 (by decide) (by decide +kernel)) (seed dr pair3 (by decide) (by decide +kernel))
    have right := (along_path (p:=13) (@edge) (along_path (p:=59) (@edge) (along_path (p:=3539) (@edge) last29 pair29 (by decide) (by decide +kernel)) pair3539 (by decide) (by decide +kernel)) pair59 (by decide) (by decide +kernel)) (seed dr pair13 (by decide) (by decide +kernel))
    exact separated_lists left right (by decide +kernel)
  · -- divisor 5
    have left := (along_path (p:=7) (@edge) (along_path (p:=17) (@edge) (along_path (p:=293) (@edge) (along_path (p:=86137) (@edge) (along_path (p:=2541841) (@edge) last11 pair11 (by decide) (by decide +kernel)) pair2541841 (by decide) (by decide +kernel)) pair86137 (by decide) (by decide +kernel)) pair293 (by decide) (by decide +kernel)) pair17 (by decide) (by decide +kernel)) (seed dr pair7 (by decide) (by decide +kernel))
    have right := last29 (seed dr pair29 (by decide) (by decide +kernel))
    exact separated_lists left right (by decide +kernel)
  · -- divisor 6
    have left := (along_path (p:=3) (@edge) last11 pair11 (by decide) (by decide +kernel)) (seed dr pair3 (by decide) (by decide +kernel))
    have right := (along_path (p:=5) (@edge) last29 pair29 (by decide) (by decide +kernel)) (seed dr pair5 (by decide) (by decide +kernel))
    exact separated_lists left right (by decide +kernel)
  · -- divisor 7
    have left := (along_path (p:=113) (@edge) last11 pair11 (by decide) (by decide +kernel)) (seed dr pair113 (by decide) (by decide +kernel))
    have right := (along_path (p:=41) (@edge) (along_path (p:=1721) (@edge) (along_path (p:=59) (@edge) (along_path (p:=3539) (@edge) last29 pair29 (by decide) (by decide +kernel)) pair3539 (by decide) (by decide +kernel)) pair59 (by decide) (by decide +kernel)) pair1721 (by decide) (by decide +kernel)) (seed dr pair41 (by decide) (by decide +kernel))
    exact separated_lists left right (by decide +kernel)
  · -- divisor 9
    have left := (along_path (p:=17) (@edge) (along_path (p:=293) (@edge) (along_path (p:=86137) (@edge) (along_path (p:=2541841) (@edge) last11 pair11 (by decide) (by decide +kernel)) pair2541841 (by decide) (by decide +kernel)) pair86137 (by decide) (by decide +kernel)) pair293 (by decide) (by decide +kernel)) (seed dr pair17 (by decide) (by decide +kernel))
    have right := (along_path (p:=5) (@edge) last29 pair29 (by decide) (by decide +kernel)) (seed dr pair5 (by decide) (by decide +kernel))
    exact separated_lists left right (by decide +kernel)
  · -- divisor 11
    have left := (along_path (p:=83) (@edge) (along_path (p:=17) (@edge) (along_path (p:=293) (@edge) (along_path (p:=86137) (@edge) (along_path (p:=2541841) (@edge) last11 pair11 (by decide) (by decide +kernel)) pair2541841 (by decide) (by decide +kernel)) pair86137 (by decide) (by decide +kernel)) pair293 (by decide) (by decide +kernel)) pair17 (by decide) (by decide +kernel)) (seed dr pair83 (by decide) (by decide +kernel))
    have right := (along_path (p:=19) (@edge) (along_path (p:=113) (@edge) (along_path (p:=983) (@edge) (along_path (p:=9377) (@edge) (along_path (p:=5) (@edge) last29 pair29 (by decide) (by decide +kernel)) pair5 (by decide) (by decide +kernel)) pair9377 (by decide) (by decide +kernel)) pair983 (by decide) (by decide +kernel)) pair113 (by decide) (by decide +kernel)) (seed dr pair19 (by decide) (by decide +kernel))
    exact separated_lists left right (by decide +kernel)
  · -- divisor 13
    have left := (along_path (p:=8179) (@edge) (along_path (p:=22301387) (@edge) (along_path (p:=70199) (@edge) (along_path (p:=617) (@edge) (along_path (p:=3929) (@edge) last11 pair11 (by decide) (by decide +kernel)) pair3929 (by decide) (by decide +kernel)) pair617 (by decide) (by decide +kernel)) pair70199 (by decide) (by decide +kernel)) pair22301387 (by decide) (by decide +kernel)) (seed dr pair8179 (by decide) (by decide +kernel))
    have right := (along_path (p:=2729) (@edge) (along_path (p:=7450169) (@edge) (along_path (p:=11348400223) (@edge) (along_path (p:=3873385293775273) (@edge) last29 pair29 (by decide) (by decide +kernel)) pair3873385293775273 (by decide) (by decide +kernel)) pair11348400223 (by decide) (by decide +kernel)) pair7450169 (by decide) (by decide +kernel)) (seed dr pair2729 (by decide) (by decide +kernel))
    exact separated_lists left right (by decide +kernel)
  · -- divisor 17
    have left := (along_path (p:=131063) (@edge) (along_path (p:=107) (@edge) last11 pair11 (by decide) (by decide +kernel)) pair107 (by decide) (by decide +kernel)) (seed dr pair131063 (by decide) (by decide +kernel))
    have right := (along_path (p:=43669) (@edge) (along_path (p:=179) (@edge) (along_path (p:=5) (@edge) last29 pair29 (by decide) (by decide +kernel)) pair5 (by decide) (by decide +kernel)) pair179 (by decide) (by decide +kernel)) (seed dr pair43669 (by decide) (by decide +kernel))
    exact separated_lists left right (by decide +kernel)
  · -- divisor 19
    have left := (along_path (p:=524269) (@edge) (along_path (p:=6197) (@edge) last11 pair11 (by decide) (by decide +kernel)) pair6197 (by decide) (by decide +kernel)) (seed dr pair524269 (by decide) (by decide +kernel))
    have right := (along_path (p:=174761) (@edge) (along_path (p:=31) (@edge) (along_path (p:=317) (@edge) (along_path (p:=5) (@edge) last29 pair29 (by decide) (by decide +kernel)) pair5 (by decide) (by decide +kernel)) pair317 (by decide) (by decide +kernel)) pair31 (by decide) (by decide +kernel)) (seed dr pair174761 (by decide) (by decide +kernel))
    exact separated_lists left right (by decide +kernel)
  · -- divisor 23
    have left := (along_path (p:=178469) (@edge) (along_path (p:=272567) (@edge) last11 pair11 (by decide) (by decide +kernel)) pair272567 (by decide) (by decide +kernel)) (seed dr pair178469 (by decide) (by decide +kernel))
    have right := (along_path (p:=43) (@edge) (along_path (p:=619) (@edge) (along_path (p:=6719) (@edge) (along_path (p:=45151663) (@edge) (along_path (p:=5) (@edge) last29 pair29 (by decide) (by decide +kernel)) pair5 (by decide) (by decide +kernel)) pair45151663 (by decide) (by decide +kernel)) pair6719 (by decide) (by decide +kernel)) pair619 (by decide) (by decide +kernel)) (seed dr pair43 (by decide) (by decide +kernel))
    exact separated_lists left right (by decide +kernel)
  · -- divisor 29
    have left := (along_path (p:=229) (@edge) (along_path (p:=89) (@edge) (along_path (p:=8009) (@edge) (along_path (p:=6659) (@edge) last11 pair11 (by decide) (by decide +kernel)) pair6659 (by decide) (by decide +kernel)) pair8009 (by decide) (by decide +kernel)) pair89 (by decide) (by decide +kernel)) (seed dr pair229 (by decide) (by decide +kernel))
    have right := (along_path (p:=53) (@edge) (along_path (p:=5) (@edge) last29 pair29 (by decide) (by decide +kernel)) pair5 (by decide) (by decide +kernel)) (seed dr pair53 (by decide) (by decide +kernel))
    exact separated_lists left right (by decide +kernel)
  · -- divisor 31
    have left := (along_path (p:=2147483629) (@edge) (along_path (p:=3299) (@edge) (along_path (p:=1555231) (@edge) (along_path (p:=586979) (@edge) last11 pair11 (by decide) (by decide +kernel)) pair586979 (by decide) (by decide +kernel)) pair1555231 (by decide) (by decide +kernel)) pair3299 (by decide) (by decide +kernel)) (seed dr pair2147483629 (by decide) (by decide +kernel))
    have right := (along_path (p:=715827881) (@edge) (along_path (p:=512409555932778017) (@edge) (along_path (p:=191) (@edge) last29 pair29 (by decide) (by decide +kernel)) pair191 (by decide) (by decide +kernel)) pair512409555932778017 (by decide) (by decide +kernel)) (seed dr pair715827881 (by decide) (by decide +kernel))
    exact separated_lists left right (by decide +kernel)
  · -- divisor 37
    have left := (along_path (p:=1759) (@edge) (along_path (p:=7757) (@edge) last11 pair11 (by decide) (by decide +kernel)) pair7757 (by decide) (by decide +kernel)) (seed dr pair1759 (by decide) (by decide +kernel))
    have right := (along_path (p:=211) (@edge) last29 pair29 (by decide) (by decide +kernel)) (seed dr pair211 (by decide) (by decide +kernel))
    exact separated_lists left right (by decide +kernel)
  · -- divisor 41
    have left := (along_path (p:=13339) (@edge) (along_path (p:=367) (@edge) last11 pair11 (by decide) (by decide +kernel)) pair367 (by decide) (by decide +kernel)) (seed dr pair13339 (by decide) (by decide +kernel))
    have right := (along_path (p:=79) (@edge) (along_path (p:=5) (@edge) last29 pair29 (by decide) (by decide +kernel)) pair5 (by decide) (by decide +kernel)) (seed dr pair79 (by decide) (by decide +kernel))
    exact separated_lists left right (by decide +kernel)
  · -- divisor 43
    have left := (along_path (p:=9697) (@edge) (along_path (p:=17) (@edge) (along_path (p:=293) (@edge) (along_path (p:=86137) (@edge) (along_path (p:=2541841) (@edge) last11 pair11 (by decide) (by decide +kernel)) pair2541841 (by decide) (by decide +kernel)) pair86137 (by decide) (by decide +kernel)) pair293 (by decide) (by decide +kernel)) pair17 (by decide) (by decide +kernel)) (seed dr pair9697 (by decide) (by decide +kernel))
    have right := (along_path (p:=421) (@edge) (along_path (p:=59219) (@edge) (along_path (p:=1201) (@edge) (along_path (p:=5) (@edge) last29 pair29 (by decide) (by decide +kernel)) pair5 (by decide) (by decide +kernel)) pair1201 (by decide) (by decide +kernel)) pair59219 (by decide) (by decide +kernel)) (seed dr pair421 (by decide) (by decide +kernel))
    exact separated_lists left right (by decide +kernel)
  · -- divisor 47
    have left := (along_path (p:=2347) (@edge) (along_path (p:=659) (@edge) last11 pair11 (by decide) (by decide +kernel)) pair659 (by decide) (by decide +kernel)) (seed dr pair2347 (by decide) (by decide +kernel))
    have right := (along_path (p:=281) (@edge) (along_path (p:=107) (@edge) (along_path (p:=5) (@edge) last29 pair29 (by decide) (by decide +kernel)) pair5 (by decide) (by decide +kernel)) pair107 (by decide) (by decide +kernel)) (seed dr pair281 (by decide) (by decide +kernel))
    exact separated_lists left right (by decide +kernel)
  · -- divisor 53
    have left := (along_path (p:=6359) (@edge) (along_path (p:=554011) (@edge) last11 pair11 (by decide) (by decide +kernel)) pair554011 (by decide) (by decide +kernel)) (seed dr pair6359 (by decide) (by decide +kernel))
    have right := (along_path (p:=103) (@edge) (along_path (p:=3559) (@edge) last29 pair29 (by decide) (by decide +kernel)) pair3559 (by decide) (by decide +kernel)) (seed dr pair103 (by decide) (by decide +kernel))
    exact separated_lists left right (by decide +kernel)
  · -- divisor 59
    have left := (along_path (p:=37159) (@edge) (along_path (p:=2273) (@edge) (along_path (p:=5168791) (@edge) (along_path (p:=2423) (@edge) (along_path (p:=189439) (@edge) last11 pair11 (by decide) (by decide +kernel)) pair189439 (by decide) (by decide +kernel)) pair2423 (by decide) (by decide +kernel)) pair5168791 (by decide) (by decide +kernel)) pair2273 (by decide) (by decide +kernel)) (seed dr pair37159 (by decide) (by decide +kernel))
    have right := (along_path (p:=2819) (@edge) (along_path (p:=59) (@edge) (along_path (p:=3539) (@edge) last29 pair29 (by decide) (by decide +kernel)) pair3539 (by decide) (by decide +kernel)) pair59 (by decide) (by decide +kernel)) (seed dr pair2819 (by decide) (by decide +kernel))
    exact separated_lists left right (by decide +kernel)
  · -- divisor 61
    have left := (along_path (p:=2305843009213693921) (@edge) (along_path (p:=373) (@edge) last11 pair11 (by decide) (by decide +kernel)) pair373 (by decide) (by decide +kernel)) (seed dr pair2305843009213693921 (by decide) (by decide +kernel))
    have right := (along_path (p:=768614336404564613) (@edge) last29 pair29 (by decide) (by decide +kernel)) (seed dr pair768614336404564613 (by decide) (by decide +kernel))
    exact separated_lists left right (by decide +kernel)
  · -- divisor 67
    have left := (along_path (p:=193707713) (@edge) (along_path (p:=135497) (@edge) (along_path (p:=18359572487) (@edge) last11 pair11 (by decide) (by decide +kernel)) pair18359572487 (by decide) (by decide +kernel)) pair135497 (by decide) (by decide +kernel)) (seed dr pair193707713 (by decide) (by decide +kernel))
    have right := (along_path (p:=7327627) (@edge) (along_path (p:=17) (@edge) (along_path (p:=293) (@edge) (along_path (p:=86137) (@edge) (along_path (p:=5) (@edge) last29 pair29 (by decide) (by decide +kernel)) pair5 (by decide) (by decide +kernel)) pair86137 (by decide) (by decide +kernel)) pair293 (by decide) (by decide +kernel)) pair17 (by decide) (by decide +kernel)) (seed dr pair7327627 (by decide) (by decide +kernel))
    exact separated_lists left right (by decide +kernel)
  · -- divisor 71
    have left := (along_path (p:=48544117) (@edge) (along_path (p:=785510447951221) (@edge) (along_path (p:=2851) (@edge) (along_path (p:=61) (@edge) last11 pair11 (by decide) (by decide +kernel)) pair61 (by decide) (by decide +kernel)) pair2851 (by decide) (by decide +kernel)) pair785510447951221 (by decide) (by decide +kernel)) (seed dr pair48544117 (by decide) (by decide +kernel))
    have right := (along_path (p:=228469) (@edge) (along_path (p:=111409) (@edge) (along_path (p:=5) (@edge) last29 pair29 (by decide) (by decide +kernel)) pair5 (by decide) (by decide +kernel)) pair111409 (by decide) (by decide +kernel)) (seed dr pair228469 (by decide) (by decide +kernel))
    exact separated_lists left right (by decide +kernel)
  · -- divisor 73
    have left := (along_path (p:=1747) (@edge) (along_path (p:=145399) (@edge) (along_path (p:=523) (@edge) last11 pair11 (by decide) (by decide +kernel)) pair523 (by decide) (by decide +kernel)) pair145399 (by decide) (by decide +kernel)) (seed dr pair1747 (by decide) (by decide +kernel))
    have right := (along_path (p:=433) (@edge) (along_path (p:=31) (@edge) (along_path (p:=317) (@edge) (along_path (p:=5) (@edge) last29 pair29 (by decide) (by decide +kernel)) pair5 (by decide) (by decide +kernel)) pair317 (by decide) (by decide +kernel)) pair31 (by decide) (by decide +kernel)) (seed dr pair433 (by decide) (by decide +kernel))
    exact separated_lists left right (by decide +kernel)
  · -- divisor 79
    have left := (along_path (p:=202029701) (@edge) last11 pair11 (by decide) (by decide +kernel)) (seed dr pair202029701 (by decide) (by decide +kernel))
    have right := (along_path (p:=2683) (@edge) (along_path (p:=5) (@edge) last29 pair29 (by decide) (by decide +kernel)) pair5 (by decide) (by decide +kernel)) (seed dr pair2683 (by decide) (by decide +kernel))
    exact separated_lists left right (by decide +kernel)
  · -- divisor 83
    have left := (along_path (p:=491) (@edge) (along_path (p:=31) (@edge) (along_path (p:=317) (@edge) (along_path (p:=14389) (@edge) (along_path (p:=4349) (@edge) (along_path (p:=41) (@edge) (along_path (p:=1721) (@edge) (along_path (p:=2551) (@edge) last11 pair11 (by decide) (by decide +kernel)) pair2551 (by decide) (by decide +kernel)) pair1721 (by decide) (by decide +kernel)) pair41 (by decide) (by decide +kernel)) pair4349 (by decide) (by decide +kernel)) pair14389 (by decide) (by decide +kernel)) pair317 (by decide) (by decide +kernel)) pair31 (by decide) (by decide +kernel)) (seed dr pair491 (by decide) (by decide +kernel))
    have right := (along_path (p:=163) (@edge) (along_path (p:=5) (@edge) last29 pair29 (by decide) (by decide +kernel)) pair5 (by decide) (by decide +kernel)) (seed dr pair163 (by decide) (by decide +kernel))
    exact separated_lists left right (by decide +kernel)
  · -- divisor 89
    have left := (along_path (p:=62020867) (@edge) (along_path (p:=1282196001817487) (@edge) last11 pair11 (by decide) (by decide +kernel)) pair1282196001817487 (by decide) (by decide +kernel)) (seed dr pair62020867 (by decide) (by decide +kernel))
    have right := (along_path (p:=173) (@edge) (along_path (p:=30097) (@edge) (along_path (p:=5) (@edge) last29 pair29 (by decide) (by decide +kernel)) pair5 (by decide) (by decide +kernel)) pair30097 (by decide) (by decide +kernel)) (seed dr pair173 (by decide) (by decide +kernel))
    exact separated_lists left right (by decide +kernel)
  · -- divisor 97
    have left := (along_path (p:=1549) (@edge) (along_path (p:=16319) (@edge) (along_path (p:=38046581) (@edge) (along_path (p:=6607) (@edge) last11 pair11 (by decide) (by decide +kernel)) pair6607 (by decide) (by decide +kernel)) pair38046581 (by decide) (by decide +kernel)) pair16319 (by decide) (by decide +kernel)) (seed dr pair1549 (by decide) (by decide +kernel))
    have right := (along_path (p:=967) (@edge) (along_path (p:=61) (@edge) (along_path (p:=89) (@edge) (along_path (p:=8009) (@edge) (along_path (p:=6659) (@edge) last29 pair29 (by decide) (by decide +kernel)) pair6659 (by decide) (by decide +kernel)) pair8009 (by decide) (by decide +kernel)) pair89 (by decide) (by decide +kernel)) pair61 (by decide) (by decide +kernel)) (seed dr pair967 (by decide) (by decide +kernel))
    exact separated_lists left right (by decide +kernel)

lemma rough_cofactor {a t : ℕ} (ht : t=2 ∨ t=3) (dt : t ∣ a+1)
    (avoid : ∀ r ∈ ([4,5,6,7,9,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97] :
      List ℕ), ¬ r ∣ a+1) :
    (a+1)/t=1 ∨ 97 < ((a+1)/t).minFac := by
  by_contra! bad
  let r := ((a+1)/t).minFac
  have d : t*r ∣ a+1 := by
    have u := Nat.mul_dvd_mul_left t (Nat.minFac_dvd ((a+1)/t))
    rwa [Nat.mul_div_cancel' dt] at u
  have hr := small_primes r (show r < 98 from Nat.lt_succ_of_le bad.2)
    (Nat.minFac_prime bad.1)
  by_cases tiny : r=2 ∨ r=3
  · apply avoid (t*r) _ d
    rcases tiny with he|he <;> rcases ht with rfl|rfl <;> rw [he] <;> decide
  apply avoid r _ ((dvd_mul_left _ _).trans d)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  omega

-- This consequence allows every multiplicity at P.
set_option maxHeartbeats 3000000 in
theorem single_row {a s P : ℕ} (hs : 1 < s) (ho : Odd s)
    (one : ∀ p ∈ s.primeFactors, p ≠ P → s.factorization p = 1)
    (lo : 4 ≤ a+1) (hi : a+1 ≤ 100) :
    ¬ OMA.S_oeis_a364131.InSeq (2^(2*a+1)*s^2) := by
  intro h
  have hk := Nat.lt_of_lt_of_le (show 1 < s^2 by nlinarith)
    (Nat.le_mul_of_pos_left (s^2) (by positivity : 0 < 2^(2*a+1)))
  have hd := factor_form hs (OMA.R_oeis_a364131_R2.shift_constraint h hk ho rfl)
  have reg : ∀ p ∈ s.primeFactors, p ≠ P →
      3 ∣ 2*s.factorization p+1 ∧ (p=5 ∨ p=11 → s.factorization p ≤ 1) := by
    intro p hp ne
    rw [one p hp ne]
    exact ⟨by decide, fun _ => le_rfl⟩
  obtain ⟨_,_,avoid⟩ := path_obstructions (fun _ hp => Nat.prime_of_mem_primeFactors hp) reg hd
  have cover : ∀ m < 101, 4 ≤ m →
      ∃ r ∈ ([4,5,6,7,9,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97] :
      List ℕ), r ∣ m := by decide +kernel
  obtain ⟨r,hr,dr⟩ := cover (a+1) (by omega) lo
  exact avoid r hr dr

/-- Two distinct repeated odd primes can obstruct the forced paths. -/
def H1 : Prop := ∀ a s : ℕ, 0 < a → Odd s → 1 < s → (a+1).minFac ≤ 97 →
    (∃ p ∈ s.primeFactors, ∃ q ∈ s.primeFactors, p ≠ q ∧
      2 ≤ s.factorization p ∧ (p=5 ∨ p=11 ∨ ¬ 3 ∣ 2*s.factorization p+1) ∧
      2 ≤ s.factorization q ∧ (q=5 ∨ q=11 ∨ ¬ 3 ∣ 2*s.factorization q+1)) →
    ¬ (2^(2*a+2)-1)*sigma 1 (s^2) ∣ 3^(2*a+1)*
      ((s.factorization.prod (fun t d => (Nat.nth Nat.Prime (Nat.primeCounting' t+1))^d)))^2

/-- m=2u forces 3, with one possible exception at 3 or 11. -/
def H2 : Prop := ∀ a s P : ℕ, 0 < a → Odd s → 1 < s →
    2 ∣ a+1 → ((a+1)/2=1 ∨ 97 < ((a+1)/2).minFac) →
    3 ∈ s.primeFactors → (P=3 ∨ P=11) → 2 ≤ s.factorization P →
    (∀ p ∈ s.primeFactors, p ≠ P →
      3 ∣ 2*s.factorization p+1 ∧ (p=5 ∨ p=11 → s.factorization p ≤ 1)) →
    ¬ (2^(2*a+2)-1)*sigma 1 (s^2) ∣ 3^(2*a+1)*
      ((s.factorization.prod (fun t d => (Nat.nth Nat.Prime (Nat.primeCounting' t+1))^d)))^2

/-- m=3u forces 5, with one possible exception at 5 or 29. -/
def H3 : Prop := ∀ a s P : ℕ, 0 < a → Odd s → 1 < s →
    3 ∣ a+1 → ((a+1)/3=1 ∨ 97 < ((a+1)/3).minFac) →
    5 ∈ s.primeFactors → (P=5 ∨ P=29) → 2 ≤ s.factorization P →
    (∀ p ∈ s.primeFactors, p ≠ P →
      3 ∣ 2*s.factorization p+1 ∧ (p=5 ∨ p=11 → s.factorization p ≤ 1)) →
    ¬ (2^(2*a+2)-1)*sigma 1 (s^2) ∣ 3^(2*a+1)*
      ((s.factorization.prod (fun t d => (Nat.nth Nat.Prime (Nat.primeCounting' t+1))^d)))^2

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a364131_R2_H2_R1.H2 := by
  intro many even triple a s ha ho hs small exception hd
  obtain ⟨P,mult,obs⟩ : ∃ P : ℕ, 2 ≤ s.factorization P ∧
      (P=5 ∨ P=11 ∨ ¬ 3 ∣ 2*s.factorization P+1) := by
    rcases exception with h|⟨p,_,h,d⟩
    · exact ⟨11,h,Or.inr (Or.inl rfl)⟩
    · exact ⟨p,h,Or.inr (Or.inr d)⟩
  have mem : P ∈ s.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]
    omega
  have reg : ∀ p ∈ s.primeFactors, p ≠ P →
      3 ∣ 2*s.factorization p+1 ∧ (p=5 ∨ p=11 → s.factorization p ≤ 1) := by
    intro p hp neq
    have pos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd (by omega : s≠0)
      (Nat.dvd_of_mem_primeFactors hp)
    by_cases single : s.factorization p = 1
    · rw [single]
      exact ⟨by decide, fun _ => le_rfl⟩
    have forbidden (bad : p=5 ∨ p=11 ∨ ¬ 3 ∣ 2*s.factorization p+1) : False :=
      many a s ha ho hs small ⟨P,mem,p,hp,neq.symm,mult,obs,by omega,bad⟩ hd
    exact ⟨Classical.byContradiction fun h => forbidden (.inr (.inr h)), fun h =>
      (forbidden (by rcases h with h|h; exact .inl h; exact .inr (.inl h))).elim⟩
  obtain ⟨two,three,avoid⟩ := path_obstructions (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    reg (factor_form hs hd)
  have d := Nat.minFac_dvd (a+1)
  by_cases h : (a+1).minFac=2
  · rw [h] at d
    exact even a s P ha ho hs d (rough_cofactor (.inl rfl) d avoid) (two d).1 (two d).2 mult reg hd
  by_cases k : (a+1).minFac=3
  · rw [k] at d
    exact triple a s P ha ho hs d (rough_cofactor (.inr rfl) d avoid) (three d).1 (three d).2 mult reg hd
  have ht := small_primes (a+1).minFac (by omega) (Nat.minFac_prime (by omega : a+1≠1))
  apply avoid _ _ d
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
  omega

end OMA.R_oeis_a364131_R2_H2_R1_H2_R1
