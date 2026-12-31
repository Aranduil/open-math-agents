/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @SudharsanAnimations (upstream commit 462622cbb4e99fd69f53fa90c533544297a24db2).
Proof from @MBMMurad (PR #106375, commit 3a8c7e35ea66d5a9e4d4b30314dff211d5c55e8a).
Source: https://github.com/MBMMurad/open-math-agents/blob/3a8c7e35ea66d5a9e4d4b30314dff211d5c55e8a/proofs/oeis-a178811.lean
Changes: added source attribution, normalized line endings, and removed unused simp arguments and tactics.
-/

import OMAStatements.S_oeis_a178811

open OMA.S_oeis_a178811

lemma a178811_bits (p : ℕ) (a : ZMod p) (bs : List Bool) (e : ℕ) :
    bs.foldl (fun z b => if b then z * z * a else z * z) (a ^ e) =
      a ^ (bs.foldl (fun k b => if b then k + k + 1 else k + k) e) := by
  induction bs generalizing e with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false =>
      change bs.foldl (fun z b => if b then z * z * a else z * z) (a ^ e * a ^ e) =
        a ^ (bs.foldl (fun k b => if b then k + k + 1 else k + k) (e + e))
      simpa only [pow_add] using ih (e + e)
    | true =>
      change bs.foldl (fun z b => if b then z * z * a else z * z) (a ^ e * a ^ e * a) =
        a ^ (bs.foldl (fun k b => if b then k + k + 1 else k + k) (e + e + 1))
      simpa only [pow_add, pow_one] using ih (e + e + 1)

-- Generate the big-endian bit list once from the exponent. Each application
-- checks both that it represents this exponent and the resulting residue.
private def expBits (e : ℕ) : List Bool :=
  (List.range (e.log2 + 1)).reverse.map e.testBit

private def expValue (e : ℕ) : ℕ :=
  (expBits e).foldl (fun k b => if b then k+k+1 else k+k) 0

private def expResult {p : ℕ} (a : ZMod p) (e : ℕ) : ZMod p :=
  (expBits e).foldl (fun z b => if b then z*z*a else z*z) 1

lemma a178811_eval {p : ℕ} (a : ZMod p) {e : ℕ} (he : expValue e = e) :
    a ^ e = expResult a e := by
  have h := a178811_bits p a (expBits e) 0
  rw [pow_zero] at h
  change expResult a e = a ^ expValue e at h
  rw [he] at h
  exact h.symm

lemma a178811_eq {p : ℕ} {a : ZMod p}
    (h : expValue (p-1) = p-1 ∧ expResult a (p-1) = 1 := by decide +kernel) : a ^ (p-1) = 1 :=
  (a178811_eval a h.1).trans h.2

lemma a178811_ne {p q u v : ℕ} {a : ZMod p} (hq : q.Prime) (hu : u.Prime)
    (hd : q ∣ u^v)
    (h : expValue ((p-1)/u) = (p-1)/u ∧ expResult a ((p-1)/u) ≠ 1 := by decide +kernel) :
    a ^ ((p-1)/q) ≠ 1 := by
  rw [Nat.prime_eq_prime_of_dvd_pow hq hu hd, a178811_eval a h.1]
  exact h.2

lemma a178811_p2 : Nat.Prime 2 := by norm_num

lemma a178811_p3 : Nat.Prime 3 := by norm_num

lemma a178811_p5 : Nat.Prime 5 := by norm_num

lemma a178811_p7 : Nat.Prime 7 := by norm_num

lemma a178811_p11 : Nat.Prime 11 := by norm_num

lemma a178811_p23 : Nat.Prime 23 := by norm_num

lemma a178811_p17 : Nat.Prime 17 := by norm_num

lemma a178811_p1361 : Nat.Prime 1361 := by
  apply lucas_primality 1361 (3 : ZMod 1361)
  · exact a178811_eq
  · intro q hq hd
    rw [show (1361 : ℕ) - 1 = 2 ^ 4 * (5 ^ 1 * (17 ^ 1)) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd
    · exact a178811_ne hq a178811_p2 hd
    · exact a178811_ne hq a178811_p5 hd
    · exact a178811_ne hq a178811_p17 hd

lemma a178811_p617 : Nat.Prime 617 := by norm_num

lemma a178811_p661 : Nat.Prime 661 := by norm_num

lemma a178811_p7933 : Nat.Prime 7933 := by
  apply lucas_primality 7933 (2 : ZMod 7933)
  · exact a178811_eq
  · intro q hq hd
    rw [show (7933 : ℕ) - 1 = 2 ^ 2 * (3 ^ 1 * (661 ^ 1)) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd
    · exact a178811_ne hq a178811_p2 hd
    · exact a178811_ne hq a178811_p3 hd
    · exact a178811_ne hq a178811_p661 hd

lemma a178811_p39157289 : Nat.Prime 39157289 := by
  apply lucas_primality 39157289 (3 : ZMod 39157289)
  · exact a178811_eq
  · intro q hq hd
    rw [show (39157289 : ℕ) - 1 = 2 ^ 3 * (617 ^ 1 * (7933 ^ 1)) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd
    · exact a178811_ne hq a178811_p2 hd
    · exact a178811_ne hq a178811_p617 hd
    · exact a178811_ne hq a178811_p7933 hd

lemma a178811_p59 : Nat.Prime 59 := by norm_num

lemma a178811_p727 : Nat.Prime 727 := by norm_num

lemma a178811_p33027611 : Nat.Prime 33027611 := by
  apply lucas_primality 33027611 (2 : ZMod 33027611)
  · exact a178811_eq
  · intro q hq hd
    rw [show (33027611 : ℕ) - 1 = 2 ^ 1 * (5 ^ 1 * (7 ^ 1 * (11 ^ 1 * (59 ^ 1 * (727 ^ 1))))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · exact a178811_ne hq a178811_p2 hd
    · exact a178811_ne hq a178811_p5 hd
    · exact a178811_ne hq a178811_p7 hd
    · exact a178811_ne hq a178811_p11 hd
    · exact a178811_ne hq a178811_p59 hd
    · exact a178811_ne hq a178811_p727 hd

lemma a178811_p13475265289 : Nat.Prime 13475265289 := by
  apply lucas_primality 13475265289 (7 : ZMod 13475265289)
  · exact a178811_eq
  · intro q hq hd
    rw [show (13475265289 : ℕ) - 1 = 2 ^ 3 * (3 ^ 1 * (17 ^ 1 * (33027611 ^ 1))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd
    · exact a178811_ne hq a178811_p2 hd
    · exact a178811_ne hq a178811_p3 hd
    · exact a178811_ne hq a178811_p17 hd
    · exact a178811_ne hq a178811_p33027611 hd

lemma a178811_p599 : Nat.Prime 599 := by norm_num

lemma a178811_p467 : Nat.Prime 467 := by norm_num

lemma a178811_p39229 : Nat.Prime 39229 := by
  apply lucas_primality 39229 (2 : ZMod 39229)
  · exact a178811_eq
  · intro q hq hd
    rw [show (39229 : ℕ) - 1 = 2 ^ 2 * (3 ^ 1 * (7 ^ 1 * (467 ^ 1))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd
    · exact a178811_ne hq a178811_p2 hd
    · exact a178811_ne hq a178811_p3 hd
    · exact a178811_ne hq a178811_p7 hd
    · exact a178811_ne hq a178811_p467 hd

lemma a178811_p640688029 : Nat.Prime 640688029 := by
  apply lucas_primality 640688029 (2 : ZMod 640688029)
  · exact a178811_eq
  · intro q hq hd
    rw [show (640688029 : ℕ) - 1 = 2 ^ 2 * (3 ^ 1 * (1361 ^ 1 * (39229 ^ 1))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd
    · exact a178811_ne hq a178811_p2 hd
    · exact a178811_ne hq a178811_p3 hd
    · exact a178811_ne hq a178811_p1361 hd
    · exact a178811_ne hq a178811_p39229 hd

set_option maxHeartbeats 4000000 in
lemma a178811_p43842128059343041 : Nat.Prime 43842128059343041 := by
  apply lucas_primality 43842128059343041 (19 : ZMod 43842128059343041)
  · exact a178811_eq
  · intro q hq hd
    rw [show (43842128059343041 : ℕ) - 1 = 2 ^ 6 * (3 ^ 1 * (5 ^ 1 * (7 ^ 1 * (17 ^ 1 * (599 ^ 1 * (640688029 ^ 1)))))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd
    · exact a178811_ne hq a178811_p2 hd
    · exact a178811_ne hq a178811_p3 hd
    · exact a178811_ne hq a178811_p5 hd
    · exact a178811_ne hq a178811_p7 hd
    · exact a178811_ne hq a178811_p17 hd
    · exact a178811_ne hq a178811_p599 hd
    · exact a178811_ne hq a178811_p640688029 hd

lemma a178811_p13 : Nat.Prime 13 := by norm_num

lemma a178811_p509 : Nat.Prime 509 := by norm_num

lemma a178811_p79 : Nat.Prime 79 := by norm_num

lemma a178811_p33181 : Nat.Prime 33181 := by
  apply lucas_primality 33181 (6 : ZMod 33181)
  · exact a178811_eq
  · intro q hq hd
    rw [show (33181 : ℕ) - 1 = 2 ^ 2 * (3 ^ 1 * (5 ^ 1 * (7 ^ 1 * (79 ^ 1)))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd
    · exact a178811_ne hq a178811_p2 hd
    · exact a178811_ne hq a178811_p3 hd
    · exact a178811_ne hq a178811_p5 hd
    · exact a178811_ne hq a178811_p7 hd
    · exact a178811_ne hq a178811_p79 hd

lemma a178811_p251 : Nat.Prime 251 := by norm_num

lemma a178811_p137 : Nat.Prime 137 := by norm_num

lemma a178811_p1097 : Nat.Prime 1097 := by
  apply lucas_primality 1097 (3 : ZMod 1097)
  · exact a178811_eq
  · intro q hq hd
    rw [show (1097 : ℕ) - 1 = 2 ^ 3 * (137 ^ 1) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · exact a178811_ne hq a178811_p2 hd
    · exact a178811_ne hq a178811_p137 hd

lemma a178811_p242305361 : Nat.Prime 242305361 := by
  apply lucas_primality 242305361 (6 : ZMod 242305361)
  · exact a178811_eq
  · intro q hq hd
    rw [show (242305361 : ℕ) - 1 = 2 ^ 4 * (5 ^ 1 * (11 ^ 1 * (251 ^ 1 * (1097 ^ 1)))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd
    · exact a178811_ne hq a178811_p2 hd
    · exact a178811_ne hq a178811_p5 hd
    · exact a178811_ne hq a178811_p11 hd
    · exact a178811_ne hq a178811_p251 hd
    · exact a178811_ne hq a178811_p1097 hd

lemma a178811_p1453832167 : Nat.Prime 1453832167 := by
  apply lucas_primality 1453832167 (5 : ZMod 1453832167)
  · exact a178811_eq
  · intro q hq hd
    rw [show (1453832167 : ℕ) - 1 = 2 ^ 1 * (3 ^ 1 * (242305361 ^ 1)) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd
    · exact a178811_ne hq a178811_p2 hd
    · exact a178811_ne hq a178811_p3 hd
    · exact a178811_ne hq a178811_p242305361 hd

lemma a178811_p130844895031 : Nat.Prime 130844895031 := by
  apply lucas_primality 130844895031 (7 : ZMod 130844895031)
  · exact a178811_eq
  · intro q hq hd
    rw [show (130844895031 : ℕ) - 1 = 2 ^ 1 * (3 ^ 2 * (5 ^ 1 * (1453832167 ^ 1))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd
    · exact a178811_ne hq a178811_p2 hd
    · exact a178811_ne hq a178811_p3 hd
    · exact a178811_ne hq a178811_p5 hd
    · exact a178811_ne hq a178811_p1453832167 hd

lemma a178811_p1151 : Nat.Prime 1151 := by
  apply lucas_primality 1151 (17 : ZMod 1151)
  · exact a178811_eq
  · intro q hq hd
    rw [show (1151 : ℕ) - 1 = 2 ^ 1 * (5 ^ 2 * (23 ^ 1)) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd
    · exact a178811_ne hq a178811_p2 hd
    · exact a178811_ne hq a178811_p5 hd
    · exact a178811_ne hq a178811_p23 hd

lemma a178811_p127 : Nat.Prime 127 := by norm_num

lemma a178811_p19051 : Nat.Prime 19051 := by
  apply lucas_primality 19051 (2 : ZMod 19051)
  · exact a178811_eq
  · intro q hq hd
    rw [show (19051 : ℕ) - 1 = 2 ^ 1 * (3 ^ 1 * (5 ^ 2 * (127 ^ 1))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd
    · exact a178811_ne hq a178811_p2 hd
    · exact a178811_ne hq a178811_p3 hd
    · exact a178811_ne hq a178811_p5 hd
    · exact a178811_ne hq a178811_p127 hd

lemma a178811_p797 : Nat.Prime 797 := by norm_num

lemma a178811_p199 : Nat.Prime 199 := by norm_num

lemma a178811_p3583 : Nat.Prime 3583 := by
  apply lucas_primality 3583 (3 : ZMod 3583)
  · exact a178811_eq
  · intro q hq hd
    rw [show (3583 : ℕ) - 1 = 2 ^ 1 * (3 ^ 2 * (199 ^ 1)) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd
    · exact a178811_ne hq a178811_p2 hd
    · exact a178811_ne hq a178811_p3 hd
    · exact a178811_ne hq a178811_p199 hd

lemma a178811_p6767892871 : Nat.Prime 6767892871 := by
  apply lucas_primality 6767892871 (3 : ZMod 6767892871)
  · exact a178811_eq
  · intro q hq hd
    rw [show (6767892871 : ℕ) - 1 = 2 ^ 1 * (3 ^ 1 * (5 ^ 1 * (79 ^ 1 * (797 ^ 1 * (3583 ^ 1))))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · exact a178811_ne hq a178811_p2 hd
    · exact a178811_ne hq a178811_p3 hd
    · exact a178811_ne hq a178811_p5 hd
    · exact a178811_ne hq a178811_p79 hd
    · exact a178811_ne hq a178811_p797 hd
    · exact a178811_ne hq a178811_p3583 hd

set_option maxHeartbeats 4000000 in
lemma a178811_p1187234650202556569 : Nat.Prime 1187234650202556569 := by
  apply lucas_primality 1187234650202556569 (3 : ZMod 1187234650202556569)
  · exact a178811_eq
  · intro q hq hd
    rw [show (1187234650202556569 : ℕ) - 1 = 2 ^ 3 * (1151 ^ 1 * (19051 ^ 1 * (6767892871 ^ 1))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd
    · exact a178811_ne hq a178811_p2 hd
    · exact a178811_ne hq a178811_p1151 hd
    · exact a178811_ne hq a178811_p19051 hd
    · exact a178811_ne hq a178811_p6767892871 hd

set_option maxHeartbeats 4000000 in
lemma a178811_p61853469184829429986091801293807909 : Nat.Prime 61853469184829429986091801293807909 := by
  apply lucas_primality 61853469184829429986091801293807909 (2 : ZMod 61853469184829429986091801293807909)
  · exact a178811_eq
  · intro q hq hd
    rw [show (61853469184829429986091801293807909 : ℕ) - 1 = 2 ^ 2 * (3 ^ 1 * (33181 ^ 1 * (130844895031 ^ 1 * (1187234650202556569 ^ 1)))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd
    · exact a178811_ne hq a178811_p2 hd
    · exact a178811_ne hq a178811_p3 hd
    · exact a178811_ne hq a178811_p33181 hd
    · exact a178811_ne hq a178811_p130844895031 hd
    · exact a178811_ne hq a178811_p1187234650202556569 hd

lemma a178811_fac (p q r s t : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) :
    (p ^ 3 * q ^ 2 * r ^ 2 * s ^ 2 * t ^ 2).factorization =
      Finsupp.single p 3 + Finsupp.single q 2 + Finsupp.single r 2 +
        Finsupp.single s 2 + Finsupp.single t 2 := by
  have hp0 : p ^ 3 ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hq0 : q ^ 2 ≠ 0 := pow_ne_zero _ hq.ne_zero
  have hr0 : r ^ 2 ≠ 0 := pow_ne_zero _ hr.ne_zero
  have hs0 : s ^ 2 ≠ 0 := pow_ne_zero _ hs.ne_zero
  have ht0 : t ^ 2 ≠ 0 := pow_ne_zero _ ht.ne_zero
  have hpq := mul_ne_zero hp0 hq0
  have hpqr := mul_ne_zero hpq hr0
  have hpqrs := mul_ne_zero hpqr hs0
  rw [Nat.factorization_mul hpqrs ht0, Nat.factorization_mul hpqr hs0,
    Nat.factorization_mul hpq hr0, Nat.factorization_mul hp0 hq0,
    hp.factorization_pow, hq.factorization_pow, hr.factorization_pow,
    hs.factorization_pow, ht.factorization_pow]

lemma a178811_fm : (10672200 : ℕ).factorization =
    Finsupp.single 2 3 + Finsupp.single 3 2 + Finsupp.single 5 2 + Finsupp.single 7 2 + Finsupp.single 11 2 := by
  calc
    (10672200 : ℕ).factorization = (2 ^ 3 * 3 ^ 2 * 5 ^ 2 * 7 ^ 2 * 11 ^ 2 : ℕ).factorization :=
      congrArg Nat.factorization (by norm_num)
    _ = _ := a178811_fac 2 3 5 7 11
      a178811_p2 a178811_p3 a178811_p5 a178811_p7 a178811_p11

lemma a178811_sm : sig 10672200 = (([3, 2, 2, 2, 2] : List ℕ) : Multiset ℕ) := by
  have hpfs : (10672200 : ℕ).primeFactors = ({2, 3, 5, 7, 11} : Finset ℕ) := by
    rw [← Nat.support_factorization, a178811_fm]
    ext z
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
      Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> omega
  have hv : ({2, 3, 5, 7, 11} : Finset ℕ).val = ([2, 3, 5, 7, 11] : List ℕ) := by decide +kernel
  unfold sig
  rw [hpfs, a178811_fm, hv]
  change ((List.map (⇑(Finsupp.single 2 3 + Finsupp.single 3 2 + Finsupp.single 5 2 + Finsupp.single 7 2 + Finsupp.single 11 2 : ℕ →₀ ℕ)) [2, 3, 5, 7, 11] : List ℕ) : Multiset ℕ) = _
  norm_num [Finsupp.add_apply, Finsupp.single_apply]

private def firstRun : ℕ := 12060988175814077525103089858803400807061146388053160933788947402094570694643847
private def secondRun := firstRun + 1

lemma a178811_fx : (firstRun : ℕ).factorization =
    Finsupp.single 23 3 + Finsupp.single 1361 2 + Finsupp.single 39157289 2 + Finsupp.single 13475265289 2 + Finsupp.single 43842128059343041 2 := by
  calc
    (firstRun : ℕ).factorization = (23 ^ 3 * 1361 ^ 2 * 39157289 ^ 2 * 13475265289 ^ 2 * 43842128059343041 ^ 2 : ℕ).factorization :=
      congrArg Nat.factorization (by decide +kernel)
    _ = _ := a178811_fac 23 1361 39157289 13475265289 43842128059343041
      a178811_p23 a178811_p1361 a178811_p39157289 a178811_p13475265289 a178811_p43842128059343041

lemma a178811_sx : sig firstRun = (([3, 2, 2, 2, 2] : List ℕ) : Multiset ℕ) := by
  have hpfs : (firstRun : ℕ).primeFactors = ({23, 1361, 39157289, 13475265289, 43842128059343041} : Finset ℕ) := by
    rw [← Nat.support_factorization, a178811_fx]
    ext z
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
      Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> omega
  have hv : ({23, 1361, 39157289, 13475265289, 43842128059343041} : Finset ℕ).val = ([23, 1361, 39157289, 13475265289, 43842128059343041] : List ℕ) := by decide +kernel
  unfold sig
  rw [hpfs, a178811_fx, hv]
  change ((List.map (⇑(Finsupp.single 23 3 + Finsupp.single 1361 2 + Finsupp.single 39157289 2 + Finsupp.single 13475265289 2 + Finsupp.single 43842128059343041 2 : ℕ →₀ ℕ)) [23, 1361, 39157289, 13475265289, 43842128059343041] : List ℕ) : Multiset ℕ) = _
  norm_num [Finsupp.add_apply, Finsupp.single_apply]

lemma a178811_fy : (secondRun : ℕ).factorization =
    Finsupp.single 2 3 + Finsupp.single 3 2 + Finsupp.single 13 2 + Finsupp.single 509 2 + Finsupp.single 61853469184829429986091801293807909 2 := by
  calc
    (secondRun : ℕ).factorization = (2 ^ 3 * 3 ^ 2 * 13 ^ 2 * 509 ^ 2 * 61853469184829429986091801293807909 ^ 2 : ℕ).factorization :=
      congrArg Nat.factorization (by decide +kernel)
    _ = _ := a178811_fac 2 3 13 509 61853469184829429986091801293807909
      a178811_p2 a178811_p3 a178811_p13 a178811_p509 a178811_p61853469184829429986091801293807909

lemma a178811_sy : sig secondRun = (([3, 2, 2, 2, 2] : List ℕ) : Multiset ℕ) := by
  have hpfs : (secondRun : ℕ).primeFactors = ({2, 3, 13, 509, 61853469184829429986091801293807909} : Finset ℕ) := by
    rw [← Nat.support_factorization, a178811_fy]
    ext z
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
      Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> omega
  have hv : ({2, 3, 13, 509, 61853469184829429986091801293807909} : Finset ℕ).val = ([2, 3, 13, 509, 61853469184829429986091801293807909] : List ℕ) := by decide +kernel
  unfold sig
  rw [hpfs, a178811_fy, hv]
  change ((List.map (⇑(Finsupp.single 2 3 + Finsupp.single 3 2 + Finsupp.single 13 2 + Finsupp.single 509 2 + Finsupp.single 61853469184829429986091801293807909 2 : ℕ →₀ ℕ)) [2, 3, 13, 509, 61853469184829429986091801293807909] : List ℕ) : Multiset ℕ) = _
  norm_num [Finsupp.add_apply, Finsupp.single_apply]

set_option maxHeartbeats 4000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a178811.main) := by
  intro h
  have hm : IsProdPrimorials 10672200 := by
    refine ⟨by norm_num, ?_⟩
    intro p q hp hq hpq
    rw [a178811_fm]
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    by_cases hbig : 11 < q
    · have h2 : q ≠ 2 := by omega
      have h3 : q ≠ 3 := by omega
      have h5 : q ≠ 5 := by omega
      have h7 : q ≠ 7 := by omega
      have h11 : q ≠ 11 := by omega
      simp [Ne.symm h2, Ne.symm h3, Ne.symm h5, Ne.symm h7, Ne.symm h11]
    · have hp2 := hp.two_le
      have hq2 := hq.two_le
      have hq11 : q ≤ 11 := by omega
      have hp11 : p ≤ 11 := by omega
      interval_cases p <;> interval_cases q <;>
        first
        | (norm_num at hp; done)
        | (norm_num at hq; done)
        | (norm_num at hpq; done)
        | norm_num
  have hpow : IsPowerful 10672200 := by
    intro p hp hd
    have hne : (10672200 : ℕ) ≠ 0 := by norm_num
    have hpos := hp.factorization_pos_of_dvd hne hd
    apply (hp.pow_dvd_iff_le_factorization hne).2
    rw [a178811_fm] at hpos ⊢
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hpos ⊢
    split_ifs at hpos ⊢ <;> omega
  have hx : sig firstRun = sig 10672200 := a178811_sx.trans a178811_sm.symm
  have hx1 : sig (firstRun + 1) = sig 10672200 := a178811_sy.trans a178811_sm.symm
  exact h 10672200 hm hpow firstRun (by decide +kernel) ⟨hx, hx1⟩
