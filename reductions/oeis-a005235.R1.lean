import OMAStatements.S_oeis_a005235

-- Reduction oeis-a005235.R1 of A005235: Fortunate numbers: least m > 1 such that m + prime(n)# is prime, where p# denotes the product of all primes <= p.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a005235_R1

open OMA.S_oeis_a005235
open Finset

-- Write P = p# and let q be the next prime. We seek a prime in (P + 1, P + q²).
-- For p > 17 the two estimates below compare counts at the common scale 6q/5.
-- Each estimate is an open hypothesis.

-- Sieve prime offsets m in (p, q²) by the forbidden classes m = -P modulo r,
-- using only the primes r > p whose cubes lie below the upper endpoint.
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 17 < prime n →
    let p := prime n
    let P := primorial p
    let q := prime (n + 1)
    let U := P + q ^ 2
    6 * q < 5 * ((Nat.primesLE (q ^ 2 - 1) \ Nat.primesLE p).filter (fun m =>
        ∀ r ∈ Nat.primesLE (Nat.nthRoot 3 (U - 1)) \ Nat.primesLE p, ¬ r ∣ m + P)).card

-- Count prime pairs r ≤ s with L < r*s < U and U ≤ r³. For each r the
-- allowed partners run from max(r, floor(L/r)+1) to floor((U-1)/r).
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 17 < prime n →
    let P := primorial (prime n)
    let q := prime (n + 1)
    let L := P + 1
    let U := P + q ^ 2
    5 * (∑ r ∈ (Nat.primesLE (Nat.sqrt (U - 1))).filter (fun r => U ≤ r ^ 3),
      (Nat.primeCounting ((U - 1) / r) - Nat.primeCounting (max (r - 1) (L / r)))) ≤ 6 * q

-- The lower endpoint excludes offset one even when P + 1 is prime.
lemma offset_spec (n : ℕ) : 1 < a n ∧ (a n + primorial (prime n)).Prime := by
  let P := primorial (prime n)
  obtain ⟨r, hr, hpr⟩ := Nat.exists_infinite_primes (P + 2)
  have h : {m : ℕ | 1 < m ∧ (m + P).Prime}.Nonempty := by
    refine ⟨r - P, ?_, ?_⟩
    · omega
    · rwa [Nat.sub_add_cancel (show P ≤ r by omega)]
  exact Nat.sInf_mem h

lemma offset_min (n m : ℕ) (hm : 1 < m) (hp : (m + primorial (prime n)).Prime) :
    a n ≤ m := by
  exact Nat.sInf_le (s := {k : ℕ | 1 < k ∧ (k + primorial (prime n)).Prime}) ⟨hm, hp⟩

-- The square criterion is from OEIS A005235 (Thomas Ordowski's comment).
-- See also @perturbedmuffin's board note 500594 on small prime divisors.
lemma translate_factor {p m r : ℕ} (hm : 1 < m) (h : (m + primorial p).Prime)
    (hr : r.Prime) (hd : r ∣ m) : p < r := by
  by_contra! he
  have hs : r ∣ m + primorial p := dvd_add hd (hr.dvd_primorial_iff.mpr he)
  have heq := (h.eq_one_or_self_of_dvd r hs).resolve_left hr.ne_one
  have hl := Nat.le_of_dvd (by omega : 0 < m) hd
  have hp := primorial_pos p
  omega

lemma next_le_factor {n r : ℕ} (hn : 1 ≤ n) (hr : r.Prime) (h : prime n < r) :
    prime (n + 1) ≤ r := by
  have mono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  unfold prime at *
  have hc : n - 1 < Nat.count Nat.Prime r := by
    apply mono.lt_iff_lt.mp
    rwa [Nat.nth_count hr]
  calc
    _ ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime r) := mono.monotone (by omega)
    _ = r := Nat.nth_count hr

lemma square_test {n m : ℕ} (hn : 1 ≤ n) (hm : 1 < m)
    (hp : (m + primorial (prime n)).Prime) (hb : m < prime (n + 1) ^ 2) :
    m.Prime := by
  by_contra h
  have hr := Nat.minFac_prime (show m ≠ 1 by omega)
  have hle := next_le_factor hn hr (translate_factor hm hp hr (Nat.minFac_dvd m))
  exact (not_le_of_gt hb) ((Nat.pow_le_pow_left hle 2).trans
    (Nat.minFac_sq_le_self (by omega : 0 < m) h))

lemma witness_test {n m : ℕ} (hn : 1 ≤ n) (hm : 1 < m)
    (hp : (m + primorial (prime n)).Prime) (hb : m < prime (n + 1) ^ 2) :
    (a n).Prime :=
  square_test hn (offset_spec n).1 (offset_spec n).2 (lt_of_le_of_lt (offset_min n m hm hp) hb)

set_option maxRecDepth 8000 in
lemma initial_witness (p : ℕ) (h : p.Prime) (hp : p ≤ 17) :
    ∃ m : ℕ, 1 < m ∧ m ≤ p ^ 2 ∧ (m + primorial p).Prime := by
  interval_cases p <;> norm_num at h
  · exact ⟨3, by decide, by decide, by decide +kernel⟩
  · exact ⟨5, by decide, by decide, by decide +kernel⟩
  · exact ⟨7, by decide, by decide, by decide +kernel⟩
  · exact ⟨13, by decide, by decide, by decide +kernel⟩
  · exact ⟨23, by decide, by decide, by decide +kernel⟩
  · exact ⟨17, by decide, by decide, by
      rw [show primorial 13 = 30030 by decide +kernel]
      norm_num⟩
  · exact ⟨19, by decide, by decide, by
      rw [show primorial 17 = 510510 by decide +kernel]
      norm_num⟩

lemma initial_case {n : ℕ} (hn : 1 ≤ n) (hp : prime n ≤ 17) : (a n).Prime := by
  obtain ⟨m, hm, hb, h⟩ := initial_witness (prime n) (Nat.prime_nth_prime _) hp
  have mono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hlt : prime n < prime (n + 1) := mono (by omega)
  exact witness_test hn hm h (lt_of_le_of_lt hb (Nat.pow_lt_pow_left hlt (by decide)))

-- A third prime factor would push the product up to at least U.
lemma cube_classification {x U : ℕ} (hx : 1 < x) (hu : x < U)
    (hcut : U ≤ x.minFac ^ 3) (hx' : ¬ x.Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≤ s ∧ U ≤ r ^ 3 ∧ x = r * s := by
  have hr := Nat.minFac_prime (show x ≠ 1 by omega)
  obtain ⟨s, he⟩ := Nat.minFac_dvd x
  have hs : 1 < s := by
    by_contra! h
    interval_cases s
    · simp at he
      omega
    · simp at he
      exact hx' (he.symm ▸ hr)
  have hd : s ∣ x := ⟨x.minFac, by rw [mul_comm]; exact he⟩
  refine ⟨x.minFac, s, hr, ?_, Nat.minFac_le_of_dvd hs hd, hcut, he⟩
  by_contra h
  have hsp := Nat.minFac_prime (show s ≠ 1 by omega)
  have hl := Nat.minFac_le_of_dvd hsp.two_le (dvd_trans (Nat.minFac_dvd s) hd)
  have hsq := (Nat.pow_le_pow_left hl 2).trans (Nat.minFac_sq_le_self (by omega : 0 < s) h)
  have hc : x.minFac ^ 3 ≤ x := calc
    _ = x.minFac * x.minFac ^ 2 := by ring
    _ ≤ x.minFac * s := Nat.mul_le_mul_left _ hsq
    _ = x := he.symm
  omega

lemma pi_card (t : ℕ) : (Nat.primesLE t).card = Nat.primeCounting t := by
  rw [Nat.primesLE_eq_filter_range, Nat.primeCounting, Nat.primeCounting',
    Nat.count_eq_card_filter_range]

lemma pi_diff_card (u v : ℕ) :
    (Nat.primesLE u \ Nat.primesLE v).card =
      Nat.primeCounting u - Nat.primeCounting v := by
  rw [← pi_card, ← pi_card]
  rcases le_total v u with hl | hl
  · exact card_sdiff_of_subset (Nat.primesLE_mono hl)
  · have hsub : Nat.primesLE u ⊆ Nat.primesLE v := Nat.primesLE_mono hl
    rw [Nat.sub_eq_zero_of_le (card_le_card hsub), sdiff_eq_empty_iff_subset.mpr hsub,
      card_empty]

-- The images of the partner sets cover all composite survivors.
lemma interval_criterion {L U : ℕ} (hL : 1 ≤ L)
    (h : (∑ r ∈ (Nat.primesLE (Nat.sqrt (U - 1))).filter (fun r => U ≤ r ^ 3),
      (Nat.primeCounting ((U - 1) / r) - Nat.primeCounting (max (r - 1) (L / r)))) <
      ((Ioo L U).filter (fun x => U ≤ x.minFac ^ 3)).card) :
    ∃ x : ℕ, L < x ∧ x < U ∧ x.Prime := by
  let R := (Nat.primesLE (Nat.sqrt (U - 1))).filter (fun r => U ≤ r ^ 3)
  let T := fun r : ℕ => Nat.primesLE ((U - 1) / r) \ Nat.primesLE (max (r - 1) (L / r))
  let M := fun r : ℕ => (T r).image (fun s => r * s)
  have hcount : (R.biUnion M).card ≤ (∑ r ∈ R,
      (Nat.primeCounting ((U - 1) / r) - Nat.primeCounting (max (r - 1) (L / r)))) := by
    refine card_biUnion_le.trans (sum_le_sum ?_)
    intro r _
    exact card_image_le.trans (pi_diff_card _ _).le
  obtain ⟨x, hx, hmiss⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hcount h)
  obtain ⟨hxI, hcut⟩ := mem_filter.mp hx
  obtain ⟨hxl, hxu⟩ := mem_Ioo.mp hxI
  refine ⟨x, hxl, hxu, ?_⟩
  by_contra hx'
  obtain ⟨r, s, hr, hs, hrs, hrc, he⟩ :=
    cube_classification (hL.trans_lt hxl) hxu hcut hx'
  have hprod : s * r = x := by rw [mul_comm, ← he]
  have hsq : r * r ≤ U - 1 :=
    (Nat.mul_le_mul_right r hrs).trans (by omega)
  have hleft : max (r - 1) (L / r) < s := by
    have ha := hr.two_le
    have hb : L / r < s := (Nat.div_lt_iff_lt_mul hr.pos).mpr (by omega)
    omega
  have hright : s ≤ (U - 1) / r := (Nat.le_div_iff_mul_le hr.pos).mpr (by omega)
  apply hmiss
  refine mem_biUnion.mpr ⟨r, mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨Nat.le_sqrt.mpr hsq, hr⟩, hrc⟩, ?_⟩
  refine mem_image.mpr ⟨s, mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hright, hs⟩, ?_⟩, he.symm⟩
  exact fun hz => (not_le_of_gt hleft) (Nat.mem_primesLE.mp hz).1

-- Translation injects the surviving offsets into the interval sieve.
lemma sift_injection (p q : ℕ) (hq : 2 ≤ q) :
    let P := primorial p
    let L := P + 1
    let U := P + q ^ 2
    ((Nat.primesLE (q ^ 2 - 1) \ Nat.primesLE p).filter (fun m =>
        ∀ r ∈ Nat.primesLE (Nat.nthRoot 3 (U - 1)) \ Nat.primesLE p, ¬ r ∣ m + P)).card ≤
      ((Ioo L U).filter (fun x => U ≤ x.minFac ^ 3)).card := by
  intro P L U
  refine card_le_card_of_injOn (fun m => m + P) ?_ (fun _ _ _ _ he => Nat.add_right_cancel he)
  intro m hm
  obtain ⟨hms, hsurv⟩ := mem_filter.mp hm
  obtain ⟨hmb, hmp⟩ := mem_sdiff.mp hms
  obtain ⟨hmq, hprime⟩ := Nat.mem_primesLE.mp hmb
  have hpm : p < m := lt_of_not_ge fun hle => hmp (Nat.mem_primesLE.mpr ⟨hle, hprime⟩)
  have hm2 := hprime.two_le
  have hq2 : 4 ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
  refine mem_filter.mpr ⟨mem_Ioo.mpr ⟨by dsimp [L]; omega, by dsimp [U]; omega⟩, ?_⟩
  by_contra! hlt
  have hr := Nat.minFac_prime (show m + P ≠ 1 by omega)
  have hd := Nat.minFac_dvd (m + P)
  have hpr : p < (m + P).minFac := by
    by_contra! hle
    have hdP : (m + P).minFac ∣ P := hr.dvd_primorial_iff.mpr hle
    have hdm := (Nat.dvd_add_iff_left hdP).mpr hd
    have he := (hprime.eq_one_or_self_of_dvd _ hdm).resolve_left hr.ne_one
    omega
  apply hsurv _ _ hd
  exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr
    ⟨(Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (by omega), hr⟩,
    fun hz => (not_le_of_gt hpr) (Nat.mem_primesLE.mp hz).1⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005235.main := by
  intro h₁ h₂ n hn
  by_cases hp : prime n ≤ 17
  · exact initial_case hn hp
  let p := prime n
  let P := primorial p
  let q := prime (n + 1)
  let L := P + 1
  let U := P + q ^ 2
  have hq : 2 ≤ q := (Nat.prime_nth_prime _).two_le
  have hrough : 6 * q < 5 * ((Ioo L U).filter (fun x => U ≤ x.minFac ^ 3)).card :=
    (h₁ n hn (lt_of_not_ge hp)).trans_le (Nat.mul_le_mul_left _ (sift_injection p q hq))
  have hgap : (∑ r ∈ (Nat.primesLE (Nat.sqrt (U - 1))).filter (fun r => U ≤ r ^ 3),
      (Nat.primeCounting ((U - 1) / r) - Nat.primeCounting (max (r - 1) (L / r)))) <
      ((Ioo L U).filter (fun x => U ≤ x.minFac ^ 3)).card := by
    have hlt := lt_of_le_of_lt (h₂ n hn (lt_of_not_ge hp)) hrough
    exact Nat.lt_of_mul_lt_mul_left hlt
  obtain ⟨x, hxl, hxu, hx⟩ := interval_criterion (by dsimp [L]; omega) hgap
  change P + 1 < x at hxl
  change x < P + q ^ 2 at hxu
  apply witness_test hn (m := x - P) (by omega)
  · change (x - P + P).Prime
    rwa [Nat.sub_add_cancel (show P ≤ x by omega)]
  · change x - P < q ^ 2
    omega

end OMA.R_oeis_a005235_R1
