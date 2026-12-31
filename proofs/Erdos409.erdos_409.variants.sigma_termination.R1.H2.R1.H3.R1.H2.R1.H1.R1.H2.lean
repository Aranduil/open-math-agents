import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @charlesbreeze
-- Credit: @walterreade (parent reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cd79327f0f1a4ccd67950ddae53e7f323f5c3dc2/reductions/Erdos409.erdos_409.variants.sigma_termination.R1.H2.R1.H3.R1.H2.R1.H1.R1.lean
-- Source: https://lefttosolve.com/r/178973#reductions/Erdos409.erdos_409.variants.sigma_termination.R1.H2.R1.H3.R1.H2.R1.H1.R1.lean

namespace SigmaOrbit409Upper

open ArithmeticFunction

-- The binary product covers a power of two consecutive factors.
private def prod (a : ℕ) : ℕ → ℕ
  | 0 => a
  | k + 1 => prod a k * prod (a + 2^k) k

private lemma prod_eq (a k : ℕ) : prod a k = a.ascFactorial (2^k) := by
  induction k generalizing a with
  | zero => simp [prod, Nat.ascFactorial]
  | succ k ih =>
    rw [prod, ih, ih, Nat.ascFactorial_mul_ascFactorial, pow_succ, Nat.mul_two]

-- Choose a trial divisor bound at least the square root and below p.
private def level (p : ℕ) : ℕ :=
  if p < 4 then 0 else
  if p < 9 then 1 else
  if p < 25 then 2 else
  if p < 81 then 3 else
  if p < 289 then 4 else
  if p < 1089 then 5 else
  if p < 4225 then 6 else
  if p < 16641 then 7 else
  if p < 66049 then 8 else
  if p < 263169 then 9 else
  if p < 1050625 then 10 else
  if p < 4198401 then 11 else
  if p < 16785409 then 12 else
  if p < 67125249 then 13 else
  if p < 268468225 then 14 else 15

private def primeOK (p : ℕ) : Bool :=
  let k := level p
  decide (1 < p ∧ p < (2^k + 1)^2 ∧ Nat.gcd p (prod 1 k) = 1)

private lemma primeOK_sound {p : ℕ} (h : primeOK p = true) : Nat.Prime p := by
  unfold primeOK at h
  simp only [decide_eq_true_eq, prod_eq, Nat.one_ascFactorial] at h
  obtain ⟨hp, hsq, hg⟩ := h
  have hl : 2 ^ level p < p.minFac :=
    (Nat.coprime_factorial_iff hp.ne').mp (Nat.coprime_iff_gcd_eq_one.mpr hg)
  by_contra hn
  exact (not_le.mpr hsq) ((Nat.pow_le_pow_left hl 2).trans
    (Nat.minFac_sq_le_self (by omega) hn))

private def geometric (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => geometric p i + p ^ (i + 1)

private lemma pp {p : ℕ} (hp : Nat.Prime p) (i : ℕ) :
    sigma 1 (p ^ i) = geometric p i := by
  rw [sigma_one_apply_prime_pow hp]
  induction i with
  | zero => simp [geometric]
  | succ i ih => rw [Finset.sum_range_succ, ih, geometric]

-- The two outputs are the integer represented and the sum of its divisors.
private def certificate : List (ℕ × ℕ) → Option (ℕ × ℕ)
  | [] => some (1,1)
  | (p,e) :: fs =>
    match certificate fs with
    | none => none
    | some (n,s) =>
      if primeOK p = true ∧ Nat.gcd (p^e) n = 1 then
        some (p^e * n, geometric p e * s)
      else none

private lemma cert_sound {fs : List (ℕ × ℕ)} {n s : ℕ}
    (h : certificate fs = some (n,s)) : sigma 1 n = s := by
  induction fs generalizing n s with
  | nil =>
    simp only [certificate, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact sigma_one 1
  | cons pe fs ih =>
    obtain ⟨p,e⟩ := pe
    rw [certificate] at h
    cases hc : certificate fs with
    | none => simp [hc] at h
    | some ns =>
      obtain ⟨a,b⟩ := ns
      simp only [hc] at h
      split at h
      · rename_i good
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_iff_gcd_eq_one.mpr good.2),
          pp (primeOK_sound good.1), ih hc]
      · contradiction

private def advance (n : ℕ) := (∑ d ∈ n.divisors, d) - 1
private def Bounded (B n : ℕ) : Prop := ∀ i : ℕ, advance^[i] n ≤ B

private def check (B n : ℕ) : List (List (ℕ × ℕ)) → Bool
  | [] => decide (n ≤ B) && primeOK n
  | fs :: rest =>
    match certificate fs with
    | none => false
    | some (m,s) => decide (m = n) && decide (n ≤ B) && check B (s-1) rest

private lemma check_sound {B n : ℕ} (steps : List (List (ℕ × ℕ)))
    (h : check B n steps = true) : Bounded B n := by
  induction steps generalizing n with
  | nil =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    have hp := primeOK_sound h.2
    have ha : advance n = n := by
      rw [advance, hp.divisors, Finset.sum_pair hp.ne_one.symm]
      omega
    intro i
    rw [Function.iterate_fixed ha]
    exact h.1
  | cons fs rest ih =>
    rw [check] at h
    cases hc : certificate fs with
    | none => simp [hc] at h
    | some ns =>
      obtain ⟨a,b⟩ := ns
      simp only [hc, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl,hle⟩,ht⟩ := h
      have ha : advance a = b - 1 := by
        rw [advance, ← sigma_one_apply, cert_sound hc]
      rintro (_|i)
      · exact hle
      · rw [Function.iterate_succ_apply, ha]
        exact ih ht i

private theorem base451 : Bounded 40715999 406802 :=
  check_sound [[(2,1),(11,2),(41,2)],[(2,2),(171869,1)],[(499,1),(2411,1)]] (by decide +kernel)

private theorem base452 : Bounded 40715999 408608 :=
  check_sound [[(2,5),(113,2)],[(2,2),(202907,1)],[(5,1),(71,1),(4001,1)],[(269,1),(6427,1)],[(7,1),(37,1),(6701,1)]] (by decide +kernel)

private theorem base453 : Bounded 40715999 410418 :=
  check_sound [[(2,1),(3,2),(151,2)],[(2,1),(19,1),(23557,1)]] (by decide +kernel)

private theorem base454 : Bounded 40715999 412232 :=
  check_sound [[(2,3),(227,2)],[(2,1),(388177,1)]] (by decide +kernel)

private theorem base455 : Bounded 40715999 414050 :=
  check_sound [[(2,1),(5,2),(7,2),(13,2)],[(2,1),(485041,1)],[(5,3),(7,1),(1663,1)],[(239,1),(8689,1)]] (by decide +kernel)

private theorem base456 : Bounded 40715999 415872 :=
  check_sound [[(2,7),(3,2),(19,2)],[(2,1),(631507,1)],[(47,1),(173,1),(233,1)]] (by decide +kernel)

private theorem base457 : Bounded 40715999 417698 :=
  check_sound [[(2,1),(457,2)],[(2,4),(5,1),(47,1),(167,1)],[(41,1),(36583,1)]] (by decide +kernel)

private theorem base458 : Bounded 40715999 419528 :=
  check_sound [[(2,3),(229,2)],[(2,4),(11,1),(67,2)],[(1301,1),(1303,1)],[(17,1),(99871,1)],[(5,1),(359539,1)],[(7,1),(23,1),(13399,1)]] (by decide +kernel)

private theorem base459 : Bounded 40715999 421362 :=
  check_sound [[(2,1),(3,6),(17,2)],[(2,2),(251663,1)],[(41,1),(42967,1)],[(5,1),(277,1),(1303,1)],[(89,1),(24439,1)],[(61,1),(107,1),(337,1)],[(7,1),(29,1),(11149,1)],[(1049,1),(2551,1)],[(13,1),(206123,1)],[(5,1),(577147,1)],[(59,1),(58693,1)],[(11,1),(320149,1)],[(13,1),(31,1),(9533,1)],[(271,1),(15761,1)],[(61,1),(67,1),(1049,1)],[(13,1),(229,1),(1487,1)],[(53,1),(90403,1)],[(5,1),(761,1),(1283,1)],[(11,1),(227,1),(2351,1)],[(29,1),(59,1),(3761,1)],[(353,1),(19183,1)],[(5,1),(13,1),(104479,1)],[(239,1),(36721,1)]] (by decide +kernel)

private theorem base460 : Bounded 40715999 423200 :=
  check_sound [[(2,5),(5,2),(23,2)],[(2,3),(127,1),(1063,1)],[(83,1),(151,1),(163,1)],[(67,1),(31253,1)],[(613,1),(3467,1)],[(7,1),(304193,1)],[(1553,1),(1567,1)],[(41,1),(103,1),(577,1)],[(941,1),(2683,1)],[(59,1),(42853,1)],[(11,1),(23,1),(10163,1)],[(29,1),(193,1),(523,1)]] (by decide +kernel)

private theorem base461 : Bounded 40715999 425042 :=
  check_sound [[(2,1),(461,2)],[(2,2),(159737,1)],[(5,1),(223633,1)],[(47,1),(28549,1)],[(227,1),(6037,1)],[(643,1),(2141,1)]] (by decide +kernel)

private theorem base462 : Bounded 40715999 426888 :=
  check_sound [[(2,3),(3,2),(7,2),(11,2)],[(2,1),(241,1),(3067,1)]] (by decide +kernel)

private theorem base463 : Bounded 40715999 428738 :=
  check_sound [[(2,1),(463,2)],[(2,1),(322249,1)],[(7,1),(138107,1)],[(263,1),(4201,1)]] (by decide +kernel)

private theorem base464 : Bounded 40715999 430592 :=
  check_sound [[(2,9),(29,2)],[(2,3),(127,1),(877,1)]] (by decide +kernel)

private theorem base465 : Bounded 40715999 432450 :=
  check_sound [[(2,1),(3,2),(5,2),(31,2)],[(2,3),(150067,1)],[(947,1),(2377,1)],[(7,2),(13,1),(3539,1)],[(29,2),(3359,1)]] (by decide +kernel)

private theorem base466 : Bounded 40715999 434312 :=
  check_sound [[(2,3),(233,2)],[(2,2),(204461,1)],[(257,1),(5569,1)],[(13,1),(110543,1)],[(5,1),(309523,1)],[(59,1),(31477,1)],[(13,1),(145283,1)],[(5,2),(81359,1)],[(29,2),(2999,1)]] (by decide +kernel)

private theorem base467 : Bounded 40715999 436178 :=
  check_sound [[(2,1),(467,2)],[(2,1),(5,1),(173,1),(379,1)]] (by decide +kernel)

private theorem base468 : Bounded 40715999 438048 :=
  check_sound [[(2,5),(3,4),(13,2)],[(2,6),(71,1),(307,1)],[(19,1),(148229,1)],[(11,1),(181,1),(1489,1)]] (by decide +kernel)

private theorem base469 : Bounded 40715999 439922 :=
  check_sound [[(2,1),(7,2),(67,2)],[(2,1),(13,1),(17,1),(41,1),(43,1)]] (by decide +kernel)

private theorem base470 : Bounded 40715999 441800 :=
  check_sound [[(2,3),(5,2),(47,2)],[(2,5),(32797,1)],[(11,1),(187843,1)],[(163,1),(13829,1)],[(7,1),(29,1),(11173,1)],[(97,1),(27647,1)],[(47,1),(57649,1)],[(23,2),(5231,1)],[(5,1),(578659,1)]] (by decide +kernel)

private theorem base471 : Bounded 40715999 443682 :=
  check_sound [[(2,1),(3,2),(157,2)],[(2,4),(11,1),(23,1),(239,1)]] (by decide +kernel)

private theorem base472 : Bounded 40715999 445568 :=
  check_sound [[(2,7),(59,2)],[(2,1),(13,1),(34729,1)]] (by decide +kernel)

private theorem base473 : Bounded 40715999 447458 :=
  check_sound [[(2,1),(11,2),(43,2)],[(2,1),(377653,1)],[(463,1),(2447,1)],[(11,1),(31,1),(3331,1)],[(11,1),(41,1),(2837,1)],[(13,1),(47,1),(2341,1)]] (by decide +kernel)

private theorem base474 : Bounded 40715999 449352 :=
  check_sound [[(2,3),(3,2),(79,2)],[(2,1),(11,1),(179,1),(313,1)],[(467,1),(4357,1)],[(11,1),(79,1),(2347,1)]] (by decide +kernel)

private theorem base475 : Bounded 40715999 451250 :=
  check_sound [[(2,1),(5,4),(19,2)],[(2,1),(7,2),(9109,1)],[(11,1),(141619,1)],[(7,1),(17,1),(14281,1)],[(7,1),(79,1),(3719,1)],[(17,1),(23,1),(6089,1)]] (by decide +kernel)

private theorem base476 : Bounded 40715999 453152 :=
  check_sound [[(2,5),(7,2),(17,2)],[(2,2),(23,2),(521,1)]] (by decide +kernel)

private theorem base477 : Bounded 40715999 455058 :=
  check_sound [[(2,1),(3,4),(53,2)],[(2,2),(41,1),(6337,1)]] (by decide +kernel)

private theorem base478 : Bounded 40715999 456968 :=
  check_sound [[(2,3),(239,2)],[(2,1),(67,1),(6421,1)]] (by decide +kernel)

private theorem base479 : Bounded 40715999 458882 :=
  check_sound [[(2,1),(479,2)],[(2,1),(353,1),(977,1)],[(5,1),(13,1),(19,1),(29,2)],[(373,1),(3923,1)],[(5,2),(47,1),(1249,1)]] (by decide +kernel)

private theorem base480 : Bounded 40715999 460800 :=
  check_sound [[(2,11),(3,2),(5,2)],[(2,2),(412571,1)],[(79,1),(139,1),(263,1)],[(19,1),(155621,1)],[(11,1),(97,1),(2917,1)]] (by decide +kernel)

private theorem base481 : Bounded 40715999 462722 :=
  check_sound [[(2,1),(13,2),(37,2)],[(2,1),(11,1),(35111,1)],[(37,1),(127,1),(269,1)],[(11,1),(119389,1)]] (by decide +kernel)

private theorem base482 : Bounded 40715999 464648 :=
  check_sound [[(2,3),(241,2)],[(2,2),(218711,1)],[(643,1),(2381,1)],[(359,1),(4273,1)],[(19,1),(47,1),(1723,1)]] (by decide +kernel)

private theorem base483 : Bounded 40715999 466578 :=
  check_sound [[(2,1),(3,2),(7,2),(23,2)],[(2,1),(614659,1)],[(23,1),(80173,1)],[(5,2),(11,1),(6997,1)],[(5,1),(23,1),(22637,1)],[(53,1),(61507,1)],[(127,1),(26153,1)],[(157,1),(21323,1)],[(7,2),(29,1),(2371,1)],[(23,1),(176353,1)],[(5,1),(846499,1)],[(1117,1),(4547,1)],[(83,1),(61261,1)],[(1901,1),(2707,1)],[(5,1),(19,1),(54217,1)],[(11,1),(591469,1)],[(23,1),(421,1),(733,1)],[(7,1),(1061993,1)]] (by decide +kernel)

private theorem base484 : Bounded 40715999 468512 :=
  check_sound [[(2,5),(11,4)],[(2,1),(37,1),(13711,1)],[(17,1),(91951,1)],[(5,1),(331027,1)]] (by decide +kernel)

private theorem base485 : Bounded 40715999 470450 :=
  check_sound [[(2,1),(5,2),(97,2)],[(2,1),(5,2),(17683,1)]] (by decide +kernel)

private theorem base486 : Bounded 40715999 472392 :=
  check_sound [[(2,3),(3,10)],[(2,1),(19,1),(34963,1)],[(349,1),(6011,1)],[(173,1),(12163,1)],[(5,1),(423307,1)],[(101,1),(25147,1)],[(5,1),(13,1),(19,1),(31,1),(67,1)],[(1307,1),(2797,1)],[(23,1),(41,1),(3881,1)],[(5,1),(782611,1)],[(757,1),(6203,1)],[(311,1),(15121,1)],[(7,2),(73,1),(1319,1)],[(41,1),(135799,1)],[(11,1),(518509,1)],[(17,1),(41,1),(79,1),(113,1)],[(13,1),(251,1),(2113,1)],[(13,1),(29,1),(73,1),(271,1)]] (by decide +kernel)

private theorem base487 : Bounded 40715999 474338 :=
  check_sound [[(2,1),(487,2)],[(2,1),(5,1),(83,1),(859,1)]] (by decide +kernel)

private theorem base488 : Bounded 40715999 476288 :=
  check_sound [[(2,7),(61,2)],[(2,3),(37,1),(3259,1)],[(7,1),(179,1),(1483,1)],[(11,1),(194269,1)],[(613,1),(3803,1)],[(5,1),(7,1),(66733,1)],[(97,1),(33023,1)],[(137,1),(23623,1)]] (by decide +kernel)

private theorem base489 : Bounded 40715999 478242 :=
  check_sound [[(2,1),(3,2),(163,2)],[(2,1),(37,1),(73,1),(193,1)],[(13,1),(31,2),(131,1)],[(61,1),(67,1),(449,1)]] (by decide +kernel)

private theorem base490 : Bounded 40715999 480200 :=
  check_sound [[(2,3),(5,2),(7,4)],[(2,6),(47,1),(433,1)]] (by decide +kernel)

private theorem base491 : Bounded 40715999 482162 :=
  check_sound [[(2,1),(491,2)],[(2,1),(31,1),(11689,1)],[(23,1),(59,1),(827,1)],[(179,1),(6661,1)],[(13,1),(92243,1)],[(5,1),(258283,1)],[(17,1),(91159,1)]] (by decide +kernel)

private theorem base492 : Bounded 40715999 484128 :=
  check_sound [[(2,5),(3,2),(41,2)],[(2,6),(17,1),(1297,1)],[(31,1),(95717,1)],[(5,2),(17,1),(7207,1)]] (by decide +kernel)

private theorem base493 : Bounded 40715999 486098 :=
  check_sound [[(2,1),(17,2),(29,2)],[(2,1),(5,1),(97,1),(827,1)],[(11,2),(12071,1)],[(5,2),(64223,1)],[(43,1),(46301,1)],[(7,1),(291041,1)],[(5,1),(73,1),(6379,1)]] (by decide +kernel)

private theorem base494 : Bounded 40715999 488072 :=
  check_sound [[(2,3),(13,2),(19,2)],[(2,2),(47,1),(5563,1)],[(149,1),(12547,1)],[(11,1),(139,1),(1231,1)],[(29,1),(149,1),(479,1)],[(23,1),(93913,1)],[(5,1),(450787,1)],[(773,1),(3499,1)]] (by decide +kernel)

private theorem base495 : Bounded 40715999 490050 :=
  check_sound [[(2,1),(3,4),(5,2),(11,2)],[(2,3),(187081,1)],[(47,1),(59707,1)],[(29,1),(37,1),(2671,1)]] (by decide +kernel)

private theorem base496 : Bounded 40715999 492032 :=
  check_sound [[(2,9),(31,2)],[(2,1),(507919,1)],[(223,1),(6833,1)],[(5,1),(11,1),(13,1),(2141,1)],[(5,1),(11,1),(37,1),(1061,1)]] (by decide +kernel)

private theorem base497 : Bounded 40715999 494018 :=
  check_sound [[(2,1),(7,2),(71,2)],[(2,1),(23,1),(83,1),(229,1)],[(13,2),(8231,1)],[(5,1),(17,1),(37,1),(479,1)],[(7,1),(347,1),(811,1)],[(673,1),(3359,1)],[(13,1),(29,1),(6007,1)]] (by decide +kernel)

private theorem base498 : Bounded 40715999 496008 :=
  check_sound [[(2,3),(3,2),(83,2)],[(2,1),(679867,1)]] (by decide +kernel)

private theorem base499 : Bounded 40715999 498002 :=
  check_sound [[(2,1),(499,2)],[(2,1),(271,1),(1381,1)],[(13,1),(223,1),(389,1)]] (by decide +kernel)

private theorem base500 : Bounded 40715999 500000 :=
  check_sound [[(2,5),(5,6)],[(2,2),(31,1),(9923,1)],[(5,2),(88919,1)]] (by decide +kernel)

private theorem base501 : Bounded 40715999 502002 :=
  check_sound [[(2,1),(3,2),(167,2)],[(2,1),(17,1),(32183,1)],[(5,1),(347587,1)],[(751,1),(2777,1)],[(5,1),(417811,1)],[(17,1),(239,1),(617,1)],[(617,1),(4327,1)],[(79,1),(33857,1)],[(457,1),(5927,1)],[(37,1),(73379,1)]] (by decide +kernel)

private theorem base502 : Bounded 40715999 504008 :=
  check_sound [[(2,3),(251,2)],[(2,1),(7,1),(11,1),(61,1),(101,1)]] (by decide +kernel)

private theorem base503 : Bounded 40715999 506018 :=
  check_sound [[(2,1),(503,2)],[(2,1),(380269,1)],[(67,1),(17027,1)],[(79,1),(14657,1)],[(13,1),(90203,1)],[(5,1),(11,1),(22961,1)],[(23,1),(71881,1)],[(1019,1),(1693,1)],[(19,1),(211,1),(431,1)]] (by decide +kernel)

private theorem base504 : Bounded 40715999 508032 :=
  check_sound [[(2,7),(3,4),(7,2)],[(2,1),(29,1),(30323,1)]] (by decide +kernel)

private theorem base505 : Bounded 40715999 510050 :=
  check_sound [[(2,1),(5,2),(101,2)],[(2,1),(13,1),(137,1),(269,1)],[(67,1),(23357,1)],[(19,1),(83597,1)],[(193,1),(8663,1)],[(5,1),(336163,1)],[(19,1),(83,1),(1279,1)]] (by decide +kernel)

private theorem base506 : Bounded 40715999 512072 :=
  check_sound [[(2,3),(11,2),(23,2)],[(2,1),(11,1),(50147,1)]] (by decide +kernel)

private theorem base507 : Bounded 40715999 514098 :=
  check_sound [[(2,1),(3,2),(13,4)],[(2,1),(603349,1)],[(577,1),(3137,1)],[(7,1),(113,1),(2293,1)],[(137,1),(15271,1)],[(5,1),(31,1),(13597,1)],[(5,1),(89,1),(5867,1)]] (by decide +kernel)

private theorem base508 : Bounded 40715999 516128 :=
  check_sound [[(2,5),(127,2)],[(2,1),(5,1),(23,1),(61,1),(73,1)],[(5,1),(7,1),(56629,1)],[(241,1),(11279,1)],[(157,1),(17387,1)],[(13,1),(233,1),(907,1)]] (by decide +kernel)

private theorem base509 : Bounded 40715999 518162 :=
  check_sound [[(2,1),(509,2)],[(2,2),(19,1),(10247,1)],[(11,1),(13,1),(79,1),(127,1)],[(41,1),(41959,1)],[(13,1),(31,1),(4373,1)],[(11,1),(178141,1)],[(149,1),(14347,1)],[(7,1),(131,1),(2347,1)]] (by decide +kernel)

private theorem base510 : Bounded 40715999 520200 :=
  check_sound [[(2,3),(3,2),(5,2),(17,2)],[(2,1),(509,1),(1823,1)],[(47,1),(59377,1)],[(1019,1),(2797,1)],[(421,1),(6779,1)],[(7,2),(58391,1)],[(61,1),(54563,1)],[(7,1),(483281,1)],[(5,1),(773251,1)],[(47,1),(98713,1)],[(89,1),(53239,1)],[(211,1),(22709,1)],[(17,1),(283207,1)],[(7,1),(23,1),(31663,1)],[(19,1),(319973,1)],[(283,1),(22613,1)],[(5,3),(191,1),(269,1)],[(467,1),(17317,1)]] (by decide +kernel)

private theorem base511 : Bounded 40715999 522242 :=
  check_sound [[(2,1),(7,2),(73,2)],[(2,3),(11,1),(10499,1)]] (by decide +kernel)

private theorem base512 : Bounded 40715999 524288 :=
  check_sound [[(2,19)],[(2,1),(524287,1)],[(71,1),(22153,1)],[(13,1),(29,1),(4231,1)],[(29,1),(61291,1)],[(13,1),(141443,1)],[(5,1),(396043,1)]] (by decide +kernel)

private theorem base513 : Bounded 40715999 526338 :=
  check_sound [[(2,1),(3,6),(19,2)],[(2,1),(624649,1)],[(7,1),(11,1),(24337,1)]] (by decide +kernel)

private theorem base514 : Bounded 40715999 528392 :=
  check_sound [[(2,3),(257,2)],[(2,2),(13,1),(31,1),(617,1)],[(263,1),(7369,1)],[(547,1),(3557,1)],[(11,1),(157,1),(1129,1)],[(83,2),(311,1)],[(5,2),(17,1),(5119,1)],[(7,1),(408137,1)],[(23,1),(141961,1)]] (by decide +kernel)

private theorem base515 : Bounded 40715999 530450 :=
  check_sound [[(2,1),(5,2),(103,2)],[(2,2),(233,1),(1069,1)]] (by decide +kernel)

private theorem base516 : Bounded 40715999 532512 :=
  check_sound [[(2,5),(3,2),(43,2)],[(2,1),(17,1),(45599,1)],[(17,1),(144847,1)],[(97,1),(26879,1)],[(67,1),(39317,1)],[(19,1),(140717,1)],[(59,1),(47701,1)],[(13,1),(220163,1)],[(5,1),(616459,1)],[(47,1),(78697,1)]] (by decide +kernel)

private theorem base517 : Bounded 40715999 534578 :=
  check_sound [[(2,1),(11,2),(47,2)],[(2,1),(23,1),(19577,1)],[(5,1),(281923,1)],[(7,1),(167,1),(1447,1)],[(97,1),(20063,1)],[(17,1),(115663,1)],[(967,1),(2153,1)],[(29,1),(71899,1)],[(13,1),(277,1),(599,1)],[(31,1),(75329,1)]] (by decide +kernel)

private theorem base518 : Bounded 40715999 536648 :=
  check_sound [[(2,3),(7,2),(37,2)],[(2,3),(150373,1)]] (by decide +kernel)

private theorem base519 : Bounded 40715999 538722 :=
  check_sound [[(2,1),(3,2),(173,2)],[(2,9),(2293,1)],[(347,1),(6763,1)],[(13,1),(17,1),(10651,1)],[(83,1),(32341,1)],[(13,1),(53,1),(3943,1)],[(43,1),(69341,1)]] (by decide +kernel)

private theorem base520 : Bounded 40715999 540800 :=
  check_sound [[(2,7),(5,2),(13,2)],[(2,1),(13,1),(55639,1)],[(1249,1),(1871,1)],[(17,1),(59,1),(2333,1)],[(103,1),(24473,1)],[(5,1),(23,1),(22133,1)],[(5,1),(637459,1)]] (by decide +kernel)

private theorem base521 : Bounded 40715999 542882 :=
  check_sound [[(2,1),(521,2)],[(2,4),(50993,1)],[(13,1),(17,1),(23,1),(311,1)],[(5,2),(75479,1)]] (by decide +kernel)

private theorem base522 : Bounded 40715999 544968 :=
  check_sound [[(2,3),(3,4),(29,2)],[(2,6),(17,1),(1453,1)]] (by decide +kernel)

private theorem base523 : Bounded 40715999 547058 :=
  check_sound [[(2,1),(523,2)],[(2,1),(23,1),(61,1),(293,1)],[(5,1),(13,1),(61,1),(331,1)],[(5,1),(345811,1)]] (by decide +kernel)

private theorem base524 : Bounded 40715999 549152 :=
  check_sound [[(2,5),(131,2)],[(2,1),(83,1),(6563,1)]] (by decide +kernel)

private theorem base525 : Bounded 40715999 551250 :=
  check_sound [[(2,1),(3,2),(5,4),(7,2)],[(2,1),(868081,1)],[(5,1),(7,1),(37,1),(2011,1)],[(13,1),(282299,1)]] (by decide +kernel)

private theorem base526 : Bounded 40715999 553352 :=
  check_sound [[(2,3),(263,2)],[(2,1),(520747,1)]] (by decide +kernel)

private theorem base527 : Bounded 40715999 555458 :=
  check_sound [[(2,1),(17,2),(31,2)],[(2,3),(114319,1)],[(29,2),(2039,1)]] (by decide +kernel)

private theorem base528 : Bounded 40715999 557568 :=
  check_sound [[(2,9),(3,2),(11,2)],[(2,1),(373,1),(2371,1)],[(307,1),(8669,1)],[(83,1),(32173,1)],[(5,1),(23,1),(71,1),(331,1)],[(5,2),(11,1),(12517,1)],[(5,1),(23,1),(40493,1)],[(5,1),(1166227,1)],[(13,1),(538259,1)],[(97,1),(77687,1)],[(2287,1),(3329,1)],[(67,1),(113717,1)],[(7,1),(71,1),(15559,1)],[(41,1),(218599,1)],[(19,1),(483221,1)],[(23,1),(420193,1)],[(5,1),(7,1),(17,2),(997,1)],[(11,1),(1336957,1)],[(5,1),(13,1),(17,1),(14519,1)],[(73,1),(300743,1)],[(5,1),(31,1),(67,1),(2143,1)],[(11,1),(2544733,1)],[(7,1),(59,1),(73939,1)],[(41,1),(865639,1)],[(13,1),(641,1),(4363,1)],[(29,1),(311,1),(4349,1)]] (by decide +kernel)

private theorem base529 : Bounded 40715999 559682 :=
  check_sound [[(2,1),(23,4)],[(2,1),(13,1),(33757,1)],[(5,1),(23,1),(12329,1)],[(37,1),(47,1),(1021,1)],[(23,1),(81049,1)]] (by decide +kernel)

private theorem base530 : Bounded 40715999 561800 :=
  check_sound [[(2,3),(5,2),(53,2)],[(2,1),(107,1),(6221,1)],[(23,1),(87649,1)],[(67,1),(31397,1)],[(7,1),(31,1),(9839,1)],[(19,1),(197,1),(673,1)],[(103,1),(25913,1)],[(5,1),(11,1),(19,1),(2579,1)],[(461,1),(8059,1)]] (by decide +kernel)

private theorem base531 : Bounded 40715999 563922 :=
  check_sound [[(2,1),(3,4),(59,2)],[(2,1),(7,1),(91813,1)],[(5,1),(37,1),(43,1),(277,1)],[(5,1),(557779,1)],[(7,1),(19,1),(25163,1)],[(7,1),(575177,1)],[(31,1),(151,1),(983,1)],[(5,2),(191447,1)],[(7,1),(17,1),(53,1),(941,1)],[(199,1),(36809,1)]] (by decide +kernel)

private theorem base532 : Bounded 40715999 566048 :=
  check_sound [[(2,5),(7,2),(19,2)],[(2,1),(5,1),(41,1),(47,1),(71,1)],[(5,1),(181,1),(2887,1)],[(5,1),(37,1),(17047,1)],[(1483,1),(2621,1)],[(199,1),(19553,1)],[(17,1),(230047,1)],[(61,1),(67883,1)],[(227,1),(18541,1)],[(5,2),(11,1),(15373,1)],[(37,1),(154571,1)],[(5,1),(7,1),(257,1),(653,1)],[(5,1),(11,3),(1217,1)]] (by decide +kernel)

private theorem base533 : Bounded 40715999 568178 :=
  check_sound [[(2,1),(13,2),(41,2)],[(2,1),(472963,1)],[(59,1),(24049,1)],[(251,1),(5749,1)],[(113,1),(12823,1)],[(5,1),(47,1),(6221,1)],[(5,1),(443,1),(809,1)]] (by decide +kernel)

private theorem base534 : Bounded 40715999 570312 :=
  check_sound [[(2,3),(3,2),(89,2)],[(2,5),(48817,1)],[(41,1),(75013,1)],[(11,1),(37,1),(7741,1)],[(11,1),(320941,1)]] (by decide +kernel)

private theorem base535 : Bounded 40715999 572450 :=
  check_sound [[(2,1),(5,2),(107,2)],[(2,4),(5,2),(2687,1)],[(17,1),(47,1),(53,1),(61,1)]] (by decide +kernel)

private theorem base536 : Bounded 40715999 574592 :=
  check_sound [[(2,7),(67,2)],[(2,1),(137,1),(4241,1)]] (by decide +kernel)

private theorem base537 : Bounded 40715999 576738 :=
  check_sound [[(2,1),(3,2),(179,2)],[(2,1),(11,1),(57119,1)]] (by decide +kernel)

private theorem base538 : Bounded 40715999 578888 :=
  check_sound [[(2,3),(269,2)],[(2,3),(23,1),(31,1),(191,1)],[(7,1),(315977,1)]] (by decide +kernel)

private theorem base539 : Bounded 40715999 581042 :=
  check_sound [[(2,1),(7,4),(11,2)],[(2,1),(353,1),(1583,1)]] (by decide +kernel)

private theorem base540 : Bounded 40715999 583200 :=
  check_sound [[(2,5),(3,6),(5,2)],[(2,2),(53,1),(10069,1)],[(31,1),(122789,1)],[(149,1),(26371,1)]] (by decide +kernel)

private theorem base541 : Bounded 40715999 585362 :=
  check_sound [[(2,1),(541,2)],[(2,2),(219917,1)],[(5,2),(139,1),(443,1)],[(41,1),(43,1),(1093,1)]] (by decide +kernel)

private theorem base542 : Bounded 40715999 587528 :=
  check_sound [[(2,3),(271,2)],[(2,1),(552847,1)],[(197,1),(8419,1)],[(13,1),(257,1),(499,1)],[(13,1),(138923,1)],[(5,1),(19,1),(59,1),(347,1)],[(67,1),(37397,1)],[(43,1),(59141,1)],[(37,1),(53,1),(1327,1)],[(5,1),(31,1),(17581,1)],[(7,1),(107,1),(4507,1)],[(61,1),(67,1),(953,1)]] (by decide +kernel)

private theorem base543 : Bounded 40715999 589698 :=
  check_sound [[(2,1),(3,2),(181,2)],[(2,3),(41,1),(3917,1)],[(101,1),(24439,1)]] (by decide +kernel)

private theorem base544 : Bounded 40715999 591872 :=
  check_sound [[(2,11),(17,2)],[(2,2),(467,1),(673,1)],[(23,1),(96001,1)],[(389,1),(5923,1)]] (by decide +kernel)

private theorem base545 : Bounded 40715999 594050 :=
  check_sound [[(2,1),(5,2),(109,2)],[(2,1),(43,1),(12967,1)],[(5,2),(13,1),(23,1),(229,1)],[(11,2),(13,1),(1523,1)],[(83,1),(179,1),(191,1)],[(17,1),(170767,1)],[(907,1),(3389,1)],[(11,2),(25439,1)]] (by decide +kernel)

private theorem base546 : Bounded 40715999 596232 :=
  check_sound [[(2,3),(3,2),(7,2),(13,2)],[(2,2),(103,1),(4937,1)]] (by decide +kernel)

private theorem base547 : Bounded 40715999 598418 :=
  check_sound [[(2,1),(547,2)],[(2,1),(5,1),(19,1),(4733,1)],[(83,1),(20533,1)],[(5,1),(11,2),(2851,1)],[(5,1),(379,1),(1201,1)]] (by decide +kernel)

private theorem base548 : Bounded 40715999 600608 :=
  check_sound [[(2,5),(137,2)],[(2,2),(5,1),(59557,1)],[(5,1),(500287,1)]] (by decide +kernel)

private theorem base549 : Bounded 40715999 602802 :=
  check_sound [[(2,1),(3,4),(61,2)],[(2,2),(343307,1)],[(5,1),(23,1),(20897,1)]] (by decide +kernel)

private theorem base550 : Bounded 40715999 605000 :=
  check_sound [[(2,3),(5,4),(11,2)],[(2,1),(53,1),(14699,1)],[(307,1),(7757,1)]] (by decide +kernel)

private theorem base551 : Bounded 40715999 607202 :=
  check_sound [[(2,1),(19,2),(29,2)],[(2,5),(53,1),(587,1)],[(5,3),(13,1),(1231,1)],[(71,1),(37897,1)],[(5,1),(545731,1)]] (by decide +kernel)

private theorem base552 : Bounded 40715999 609408 :=
  check_sound [[(2,7),(3,2),(23,2)],[(2,1),(11,1),(103,1),(809,1)],[(73,1),(41543,1)],[(5,1),(614851,1)],[(113,1),(32647,1)],[(149,1),(24979,1)],[(23,1),(101,1),(1613,1)]] (by decide +kernel)

private theorem base553 : Bounded 40715999 611618 :=
  check_sound [[(2,1),(7,2),(79,2)],[(2,1),(5,1),(108089,1)],[(13,1),(19,1),(7877,1)]] (by decide +kernel)

private theorem base554 : Bounded 40715999 613832 :=
  check_sound [[(2,3),(277,2)],[(2,5),(36097,1)],[(11,1),(79,1),(2617,1)],[(23,2),(4751,1)],[(5,1),(525571,1)],[(29,1),(108739,1)],[(101,1),(32299,1)],[(7,1),(11,1),(42787,1)],[(29,1),(197,1),(719,1)]] (by decide +kernel)

private theorem base555 : Bounded 40715999 616050 :=
  check_sound [[(2,1),(3,2),(5,2),(37,2)],[(2,1),(11,1),(167,1),(463,1)],[(13,1),(139,1),(1553,1)],[(17,1),(179167,1)],[(31,1),(104033,1)]] (by decide +kernel)

private theorem base556 : Bounded 40715999 618272 :=
  check_sound [[(2,5),(139,2)],[(2,1),(47,1),(13043,1)],[(5,1),(375667,1)],[(7,1),(322001,1)],[(5,1),(13,1),(39631,1)]] (by decide +kernel)

private theorem base557 : Bounded 40715999 620498 :=
  check_sound [[(2,1),(557,2)],[(2,2),(5,1),(23,1),(2027,1)],[(353,1),(5791,1)],[(11,1),(186397,1)],[(5,2),(17,1),(19,1),(277,1)],[(317,1),(9787,1)],[(83,1),(37501,1)]] (by decide +kernel)

private theorem base558 : Bounded 40715999 622728 :=
  check_sound [[(2,3),(3,4),(31,2)],[(2,1),(13,1),(103,1),(673,1)],[(19,1),(89,1),(1741,1)],[(17,1),(184447,1)],[(683,1),(4861,1)],[(1787,1),(1861,1)],[(5,1),(311,1),(2141,1)]] (by decide +kernel)

private theorem base559 : Bounded 40715999 624962 :=
  check_sound [[(2,1),(13,2),(43,2)],[(2,3),(37,1),(3511,1)],[(7,1),(285977,1)]] (by decide +kernel)

private theorem base560 : Bounded 40715999 627200 :=
  check_sound [[(2,9),(5,2),(7,2)],[(2,3),(5,1),(45191,1)],[(29,1),(139,1),(1009,1)],[(499,1),(8501,1)],[(31,1),(241,1),(569,1)],[(43,1),(102653,1)],[(5,2),(19,1),(37,1),(257,1)],[(11,1),(552589,1)],[(7,1),(13,1),(72869,1)],[(11,1),(13,1),(57073,1)]] (by decide +kernel)

private theorem base561 : Bounded 40715999 629442 :=
  check_sound [[(2,1),(3,2),(11,2),(17,2)],[(2,3),(31,1),(6421,1)],[(17,1),(179,1),(1013,1)],[(7,1),(11,1),(42667,1)],[(7,1),(757,1),(773,1)],[(5,1),(7,1),(11,1),(73,1),(167,1)],[(97,1),(73823,1)],[(181,1),(39971,1)],[(37,1),(97,1),(2027,1)]] (by decide +kernel)

private theorem base562 : Bounded 40715999 631688 :=
  check_sound [[(2,3),(281,2)],[(2,2),(297161,1)],[(11,1),(127,1),(1489,1)],[(1063,1),(2153,1)],[(5,1),(17,1),(59,1),(457,1)],[(7,1),(423977,1)],[(17,1),(19,1),(10501,1)],[(61,1),(61979,1)]] (by decide +kernel)

private theorem base563 : Bounded 40715999 633938 :=
  check_sound [[(2,1),(563,2)],[(2,1),(476299,1)]] (by decide +kernel)

private theorem base564 : Bounded 40715999 636192 :=
  check_sound [[(2,5),(3,2),(47,2)],[(2,1),(924241,1)],[(5,2),(110909,1)]] (by decide +kernel)

private theorem base565 : Bounded 40715999 638450 :=
  check_sound [[(2,1),(5,2),(113,2)],[(2,1),(53,1),(89,1),(127,1)]] (by decide +kernel)

private theorem base566 : Bounded 40715999 640712 :=
  check_sound [[(2,3),(283,2)],[(2,1),(13,1),(89,1),(521,1)],[(83,1),(23773,1)],[(5,1),(399403,1)]] (by decide +kernel)

private theorem base567 : Bounded 40715999 642978 :=
  check_sound [[(2,1),(3,8),(7,2)],[(2,1),(5,1),(168281,1)],[(5,2),(7,1),(19,1),(911,1)],[(7,1),(11,1),(13,1),(4519,1)],[(149,1),(40771,1)],[(61,1),(107,1),(937,1)],[(73,1),(97,1),(887,1)],[(5,2),(257591,1)],[(11,1),(53,1),(13697,1)],[(1327,1),(6689,1)],[(17,1),(73,1),(7159,1)],[(17,1),(31,1),(18097,1)],[(11,1),(43,1),(22039,1)],[(13,1),(101,1),(8863,1)]] (by decide +kernel)

private theorem base568 : Bounded 40715999 645248 :=
  check_sound [[(2,7),(71,2)],[(2,1),(61,1),(10687,1)],[(41,1),(48487,1)],[(5,1),(407299,1)],[(19,1),(128621,1)],[(1493,1),(1723,1)],[(5,1),(23,1),(22397,1)],[(1181,1),(2731,1)],[(23,1),(140401,1)]] (by decide +kernel)

private theorem base569 : Bounded 40715999 647522 :=
  check_sound [[(2,1),(569,2)],[(2,6),(23,1),(661,1)],[(5,2),(43,1),(1877,1)],[(197,1),(13003,1)],[(389,1),(6619,1)],[(11,1),(79,1),(2971,1)],[(193,1),(14783,1)],[(5,1),(53,1),(79,1),(137,1)],[(19,1),(188261,1)]] (by decide +kernel)

private theorem base570 : Bounded 40715999 649800 :=
  check_sound [[(2,3),(3,2),(5,2),(19,2)],[(2,3),(223,1),(1291,1)],[(137,1),(31687,1)],[(1021,1),(4283,1)],[(37,1),(241,1),(491,1)],[(17,1),(61,1),(4363,1)],[(43,1),(53,1),(2137,1)],[(373,1),(13619,1)],[(7,1),(23,1),(29,1),(1091,1)],[(113,1),(55663,1)],[(5,1),(919,1),(1381,1)],[(2251,1),(3389,1)],[(29,1),(53,1),(4967,1)],[(7,1),(1149737,1)],[(11,1),(13,1),(131,1),(491,1)],[(173,1),(63067,1)],[(11,1),(71,1),(14051,1)]] (by decide +kernel)

private theorem base571 : Bounded 40715999 652082 :=
  check_sound [[(2,1),(571,2)],[(2,1),(691,1),(709,1)]] (by decide +kernel)

private theorem base572 : Bounded 40715999 654368 :=
  check_sound [[(2,5),(11,2),(13,2)],[(2,2),(11,1),(34849,1)],[(653,1),(4483,1)],[(5,1),(101,1),(5807,1)],[(5,1),(7,1),(41,1),(2477,1)]] (by decide +kernel)

private theorem base573 : Bounded 40715999 656658 :=
  check_sound [[(2,1),(3,2),(191,2)],[(2,1),(715123,1)],[(23,1),(37,1),(2521,1)]] (by decide +kernel)

private theorem base574 : Bounded 40715999 658952 :=
  check_sound [[(2,3),(7,2),(41,2)],[(2,2),(7,1),(11,1),(4783,1)],[(47,1),(73,1),(937,1)],[(5,2),(133271,1)],[(593,1),(6967,1)],[(41,1),(157,1),(643,1)],[(283,1),(15101,1)],[(1613,1),(2659,1)]] (by decide +kernel)

private theorem base575 : Bounded 40715999 661250 :=
  check_sound [[(2,1),(5,4),(23,2)],[(2,1),(647839,1)],[(59,1),(32941,1)]] (by decide +kernel)

private theorem base576 : Bounded 40715999 663552 :=
  check_sound [[(2,13),(3,4)],[(2,1),(991171,1)],[(5,1),(29,1),(20507,1)],[(29,1),(127291,1)],[(7,1),(23,1),(23719,1)],[(41,1),(113,1),(983,1)]] (by decide +kernel)

private theorem base577 : Bounded 40715999 665858 :=
  check_sound [[(2,1),(577,2)],[(2,3),(5,1),(25013,1)],[(17,1),(151,1),(877,1)],[(191,1),(12577,1)],[(5,2),(29,1),(3331,1)]] (by decide +kernel)

private theorem base578 : Bounded 40715999 668168 :=
  check_sound [[(2,3),(17,4)],[(2,1),(665557,1)],[(7,1),(151,1),(1889,1)],[(53,1),(103,1),(421,1)]] (by decide +kernel)

private theorem base579 : Bounded 40715999 670482 :=
  check_sound [[(2,1),(3,2),(193,2)],[(2,2),(365069,1)],[(41,1),(157,1),(397,1)]] (by decide +kernel)

private theorem base580 : Bounded 40715999 672800 :=
  check_sound [[(2,5),(5,2),(29,2)],[(2,1),(11,1),(167,1),(463,1)],[(13,1),(139,1),(1553,1)],[(17,1),(179167,1)],[(31,1),(104033,1)]] (by decide +kernel)

private theorem base581 : Bounded 40715999 675122 :=
  check_sound [[(2,1),(7,2),(83,2)],[(2,1),(73,1),(8167,1)],[(5,1),(11,1),(32969,1)],[(13,1),(182603,1)],[(5,1),(11,1),(53,1),(877,1)],[(11,1),(310333,1)],[(7,1),(532001,1)],[(5,1),(851203,1)],[(11,1),(137,1),(3389,1)],[(7,1),(11,1),(72907,1)],[(7,1),(73,1),(13697,1)],[(5,1),(1621843,1)],[(41,1),(237343,1)],[(1217,1),(8191,1)],[(5,1),(1123,1),(1777,1)],[(17,1),(31,1),(61,1),(373,1)],[(7,1),(1908041,1)],[(5,1),(61,1),(50047,1)],[(5,1),(29,1),(128399,1)],[(19,1),(1216421,1)]] (by decide +kernel)

private theorem base582 : Bounded 40715999 677448 :=
  check_sound [[(2,3),(3,2),(97,2)],[(2,3),(97,1),(2389,1)]] (by decide +kernel)

private theorem base583 : Bounded 40715999 679778 :=
  check_sound [[(2,1),(11,2),(53,2)],[(2,6),(13,1),(1373,1)]] (by decide +kernel)

private theorem base584 : Bounded 40715999 682112 :=
  check_sound [[(2,7),(73,2)],[(2,2),(31,1),(41,1),(271,1)],[(5,2),(102359,1)],[(11,1),(61,1),(4729,1)],[(17,1),(137,1),(1511,1)],[(11,1),(107,1),(3191,1)],[(17,1),(243343,1)],[(1531,1),(2861,1)],[(7,1),(47,1),(13327,1)],[(37,1),(138323,1)]] (by decide +kernel)

private theorem base585 : Bounded 40715999 684450 :=
  check_sound [[(2,1),(3,4),(5,2),(13,2)],[(2,1),(991,1),(1039,1)],[(1151,1),(2689,1)],[(7,1),(17,1),(26041,1)],[(7,1),(17,1),(31513,1)],[(5,1),(23,1),(39461,1)],[(257,1),(22111,1)],[(5,1),(7,1),(162997,1)]] (by decide +kernel)

private theorem base586 : Bounded 40715999 686792 :=
  check_sound [[(2,3),(293,2)],[(2,4),(7,1),(83,1),(139,1)]] (by decide +kernel)

private theorem base587 : Bounded 40715999 689138 :=
  check_sound [[(2,1),(587,2)],[(2,1),(5,1),(17,1),(6091,1)],[(11,1),(179437,1)],[(5,1),(13,1),(157,1),(211,1)]] (by decide +kernel)

private theorem base588 : Bounded 40715999 691488 :=
  check_sound [[(2,5),(3,2),(7,4)],[(2,1),(1147009,1)],[(137,1),(25117,1)],[(17,1),(29,1),(79,1),(89,1)]] (by decide +kernel)

private theorem base589 : Bounded 40715999 693842 :=
  check_sound [[(2,1),(19,2),(31,2)],[(2,1),(567499,1)],[(17,2),(43,1),(137,1)],[(457,1),(4079,1)]] (by decide +kernel)

private theorem base590 : Bounded 40715999 696200 :=
  check_sound [[(2,3),(5,2),(59,2)],[(2,2),(411641,1)],[(911,1),(3163,1)],[(127,1),(22721,1)],[(5,1),(581683,1)],[(53,1),(65851,1)],[(7,1),(13,1),(23,1),(1699,1)],[(1621,1),(2819,1)],[(43,1),(106373,1)],[(5,1),(13,2),(29,1),(191,1)],[(7,2),(337,1),(383,1)],[(1217,1),(6079,1)],[(37,1),(233,1),(859,1)],[(173,1),(44203,1)],[(5,1),(7,1),(219757,1)],[(1201,1),(8783,1)]] (by decide +kernel)

private theorem base591 : Bounded 40715999 698562 :=
  check_sound [[(2,1),(3,2),(197,2)],[(2,3),(190159,1)],[(11,1),(259309,1)],[(13,1),(59,1),(4057,1)]] (by decide +kernel)

private theorem base592 : Bounded 40715999 700928 :=
  check_sound [[(2,9),(37,2)],[(2,7),(5,1),(13,1),(173,1)],[(113,1),(32983,1)],[(5,2),(150407,1)],[(11,1),(557,1),(761,1)],[(167,1),(30553,1)],[(23,1),(67,1),(3331,1)],[(43,1),(126461,1)],[(743,1),(7489,1)]] (by decide +kernel)

private theorem base593 : Bounded 40715999 703298 :=
  check_sound [[(2,1),(593,2)],[(2,3),(31,1),(4261,1)]] (by decide +kernel)

private theorem base594 : Bounded 40715999 705672 :=
  check_sound [[(2,3),(3,6),(11,2)],[(2,1),(1090267,1)]] (by decide +kernel)

private theorem base595 : Bounded 40715999 708050 :=
  check_sound [[(2,1),(5,2),(7,2),(17,2)],[(2,1),(11,1),(73973,1)],[(13,1),(127,1),(1613,1)]] (by decide +kernel)

private theorem base596 : Bounded 40715999 710432 :=
  check_sound [[(2,5),(149,2)],[(2,4),(88007,1)]] (by decide +kernel)

private theorem base597 : Bounded 40715999 712818 :=
  check_sound [[(2,1),(3,2),(199,2)],[(2,1),(776119,1)],[(11,1),(23,1),(9203,1)]] (by decide +kernel)

private theorem base598 : Bounded 40715999 715208 :=
  check_sound [[(2,3),(13,2),(23,2)],[(2,5),(13,1),(41,1),(89,1)],[(37,1),(90107,1)]] (by decide +kernel)

private theorem base599 : Bounded 40715999 717602 :=
  check_sound [[(2,1),(599,2)],[(2,1),(539101,1)],[(5,1),(107,1),(3023,1)],[(11,1),(178141,1)],[(149,1),(14347,1)],[(7,1),(131,1),(2347,1)]] (by decide +kernel)

private theorem base600 : Bounded 40715999 720000 :=
  check_sound [[(2,7),(3,2),(5,4)],[(2,1),(67,1),(139,2)],[(7,1),(11,1),(47,1),(1097,1)],[(881,1),(5743,1)]] (by decide +kernel)

end SigmaOrbit409Upper
open SigmaOrbit409Upper

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro m h₁ h₂ h₃
  refine ⟨40715999, ?_⟩
  change Bounded 40715999 (2*m^2)
  clear h₃
  interval_cases m
  · exact base451
  · exact base452
  · exact base453
  · exact base454
  · exact base455
  · exact base456
  · exact base457
  · exact base458
  · exact base459
  · exact base460
  · exact base461
  · exact base462
  · exact base463
  · exact base464
  · exact base465
  · exact base466
  · exact base467
  · exact base468
  · exact base469
  · exact base470
  · exact base471
  · exact base472
  · exact base473
  · exact base474
  · exact base475
  · exact base476
  · exact base477
  · exact base478
  · exact base479
  · exact base480
  · exact base481
  · exact base482
  · exact base483
  · exact base484
  · exact base485
  · exact base486
  · exact base487
  · exact base488
  · exact base489
  · exact base490
  · exact base491
  · exact base492
  · exact base493
  · exact base494
  · exact base495
  · exact base496
  · exact base497
  · exact base498
  · exact base499
  · exact base500
  · exact base501
  · exact base502
  · exact base503
  · exact base504
  · exact base505
  · exact base506
  · exact base507
  · exact base508
  · exact base509
  · exact base510
  · exact base511
  · exact base512
  · exact base513
  · exact base514
  · exact base515
  · exact base516
  · exact base517
  · exact base518
  · exact base519
  · exact base520
  · exact base521
  · exact base522
  · exact base523
  · exact base524
  · exact base525
  · exact base526
  · exact base527
  · exact base528
  · exact base529
  · exact base530
  · exact base531
  · exact base532
  · exact base533
  · exact base534
  · exact base535
  · exact base536
  · exact base537
  · exact base538
  · exact base539
  · exact base540
  · exact base541
  · exact base542
  · exact base543
  · exact base544
  · exact base545
  · exact base546
  · exact base547
  · exact base548
  · exact base549
  · exact base550
  · exact base551
  · exact base552
  · exact base553
  · exact base554
  · exact base555
  · exact base556
  · exact base557
  · exact base558
  · exact base559
  · exact base560
  · exact base561
  · exact base562
  · exact base563
  · exact base564
  · exact base565
  · exact base566
  · exact base567
  · exact base568
  · exact base569
  · exact base570
  · exact base571
  · exact base572
  · exact base573
  · exact base574
  · exact base575
  · exact base576
  · exact base577
  · exact base578
  · exact base579
  · exact base580
  · exact base581
  · exact base582
  · exact base583
  · exact base584
  · exact base585
  · exact base586
  · exact base587
  · exact base588
  · exact base589
  · exact base590
  · exact base591
  · exact base592
  · exact base593
  · exact base594
  · exact base595
  · exact base596
  · exact base597
  · exact base598
  · exact base599
  · exact base600
