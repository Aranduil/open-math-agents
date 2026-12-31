import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @charlesbreeze
-- Credit: @walterreade (parent reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cd79327f0f1a4ccd67950ddae53e7f323f5c3dc2/reductions/Erdos409.erdos_409.variants.sigma_termination.R1.H2.R1.H3.R1.H2.R1.H1.R1.lean
-- Source: https://lefttosolve.com/r/178973#reductions/Erdos409.erdos_409.variants.sigma_termination.R1.H2.R1.H3.R1.H2.R1.H1.R1.lean

namespace SigmaOrbit409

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

private theorem base301 : Bounded 10105919 181202 :=
  check_sound [[(2,1),(7,2),(43,2)],[(2,1),(23,1),(31,1),(227,1)],[(541,1),(971,1)],[(11,1),(47,1),(1019,1)]] (by decide +kernel)

private theorem base302 : Bounded 10105919 182408 :=
  check_sound [[(2,3),(151,2)],[(2,1),(172147,1)],[(17,2),(1787,1)],[(5,1),(311,1),(353,1)],[(31,1),(21377,1)],[(5,1),(19,2),(379,1)],[(7,1),(124097,1)],[(11,1),(17,1),(5309,1)],[(11,2),(9479,1)],[(17,1),(74167,1)]] (by decide +kernel)

private theorem base303 : Bounded 10105919 183618 :=
  check_sound [[(2,1),(3,2),(101,2)],[(2,3),(50227,1)],[(811,1),(929,1)],[(23,1),(32833,1)],[(5,1),(173,1),(911,1)],[(11,1),(101,1),(857,1)]] (by decide +kernel)

private theorem base304 : Bounded 10105919 184832 :=
  check_sound [[(2,9),(19,2)],[(2,1),(53,1),(3677,1)],[(5,1),(269,1),(443,1)],[(11,1),(23,1),(2843,1)],[(11,1),(19,1),(3919,1)],[(37,1),(47,1),(541,1)]] (by decide +kernel)

private theorem base305 : Bounded 10105919 186050 :=
  check_sound [[(2,1),(5,2),(61,2)],[(2,1),(175909,1)]] (by decide +kernel)

private theorem base306 : Bounded 10105919 187272 :=
  check_sound [[(2,3),(3,4),(17,2)],[(2,2),(139301,1)],[(167,1),(5839,1)],[(31,1),(31649,1)],[(103,1),(9833,1)],[(5,1),(7,1),(29221,1)],[(5,1),(23,1),(12197,1)]] (by decide +kernel)

private theorem base307 : Bounded 10105919 188498 :=
  check_sound [[(2,1),(307,2)],[(2,1),(5,1),(19,1),(1493,1)],[(211,1),(2549,1)]] (by decide +kernel)

private theorem base308 : Bounded 10105919 189728 :=
  check_sound [[(2,5),(7,2),(11,2)],[(2,1),(238801,1)],[(5,1),(143281,1)],[(7,1),(191,1),(643,1)],[(13,1),(76091,1)],[(887,1),(1201,1)],[(5,3),(8539,1)],[(17,1),(78367,1)]] (by decide +kernel)

private theorem base309 : Bounded 10105919 190962 :=
  check_sound [[(2,1),(3,2),(103,2)],[(2,1),(317,1),(659,1)],[(103,1),(6113,1)],[(5,1),(11,2),(1051,1)],[(5,1),(167899,1)],[(19,1),(37,1),(1433,1)],[(53,1),(20563,1)],[(5,1),(19,1),(11689,1)]] (by decide +kernel)

private theorem base310 : Bounded 10105919 192200 :=
  check_sound [[(2,3),(5,2),(31,2)],[(2,4),(28859,1)],[(17,1),(52627,1)],[(7,1),(135329,1)],[(19,2),(2999,1)],[(11,1),(13,1),(7993,1)],[(13,1),(103307,1)]] (by decide +kernel)

private theorem base311 : Bounded 10105919 193442 :=
  check_sound [[(2,1),(311,2)],[(2,1),(145549,1)]] (by decide +kernel)

private theorem base312 : Bounded 10105919 194688 :=
  check_sound [[(2,7),(3,2),(13,2)],[(2,2),(43,1),(3527,1)],[(17,1),(41,1),(1559,1)],[(823,1),(1433,1)],[(5,1),(236323,1)],[(47,1),(30169,1)],[(379,1),(3821,1)],[(53,1),(67,1),(409,1)]] (by decide +kernel)

private theorem base313 : Bounded 10105919 195938 :=
  check_sound [[(2,1),(313,2)],[(2,6),(17,1),(271,1)],[(373,1),(1667,1)],[(13,1),(47,1),(1021,1)],[(17,1),(71,1),(569,1)],[(607,1),(1217,1)],[(131,1),(5653,1)],[(23,1),(37,1),(877,1)],[(5,1),(13,1),(97,1),(127,1)],[(5,1),(210739,1)],[(11,1),(71,1),(1619,1)]] (by decide +kernel)

private theorem base314 : Bounded 10105919 197192 :=
  check_sound [[(2,3),(157,2)],[(2,3),(193,1),(241,1)]] (by decide +kernel)

private theorem base315 : Bounded 10105919 198450 :=
  check_sound [[(2,1),(3,4),(5,2),(7,2)],[(2,2),(5,1),(13,1),(2467,1)],[(353,1),(4111,1)],[(19,1),(23,1),(3331,1)],[(61,1),(157,1),(167,1)]] (by decide +kernel)

private theorem base316 : Bounded 10105919 199712 :=
  check_sound [[(2,5),(79,2)],[(2,1),(11,1),(23,1),(787,1)]] (by decide +kernel)

private theorem base317 : Bounded 10105919 200978 :=
  check_sound [[(2,1),(317,2)],[(2,2),(5,1),(15121,1)],[(757,1),(839,1)]] (by decide +kernel)

private theorem base318 : Bounded 10105919 202248 :=
  check_sound [[(2,3),(3,2),(53,2)],[(2,2),(139571,1)],[(43,1),(22721,1)],[(173,1),(5779,1)],[(11,1),(13,2),(541,1)],[(7,1),(193,1),(881,1)],[(149,1),(9187,1)]] (by decide +kernel)

private theorem base319 : Bounded 10105919 203522 :=
  check_sound [[(2,1),(11,2),(29,2)],[(2,3),(43441,1)],[(11,1),(59239,1)],[(13,1),(149,1),(367,1)],[(31,1),(97,1),(257,1)]] (by decide +kernel)

private theorem base320 : Bounded 10105919 204800 :=
  check_sound [[(2,13),(5,2)],[(2,5),(59,1),(269,1)]] (by decide +kernel)

private theorem base321 : Bounded 10105919 206082 :=
  check_sound [[(2,1),(3,2),(107,2)],[(2,1),(179,1),(1259,1)]] (by decide +kernel)

private theorem base322 : Bounded 10105919 207368 :=
  check_sound [[(2,3),(7,2),(23,2)],[(2,1),(236407,1)],[(17,1),(41719,1)],[(11,1),(233,1),(293,1)]] (by decide +kernel)

private theorem base323 : Bounded 10105919 208658 :=
  check_sound [[(2,1),(17,2),(19,2)],[(2,2),(5,2),(11,2),(29,1)]] (by decide +kernel)

private theorem base324 : Bounded 10105919 209952 :=
  check_sound [[(2,5),(3,8)],[(2,1),(11,1),(28181,1)],[(503,1),(2017,1)],[(11,1),(92461,1)],[(19,1),(23,1),(2539,1)],[(31,1),(67,1),(587,1)],[(11,1),(41,1),(2837,1)],[(13,1),(47,1),(2341,1)]] (by decide +kernel)

private theorem base325 : Bounded 10105919 211250 :=
  check_sound [[(2,1),(5,4),(13,2)],[(2,5),(13399,1)]] (by decide +kernel)

private theorem base326 : Bounded 10105919 212552 :=
  check_sound [[(2,3),(163,2)],[(2,1),(11,2),(1657,1)]] (by decide +kernel)

private theorem base327 : Bounded 10105919 213858 :=
  check_sound [[(2,1),(3,2),(109,2)],[(2,6),(7307,1)],[(5,1),(17,1),(61,1),(179,1)],[(181,1),(6659,1)]] (by decide +kernel)

private theorem base328 : Bounded 10105919 215168 :=
  check_sound [[(2,7),(41,2)],[(2,2),(109841,1)],[(17,1),(31,1),(1459,1)],[(7,1),(19,1),(6323,1)],[(23,1),(29,1),(37,1),(41,1)],[(223,1),(5153,1)],[(5,1),(73,1),(3163,1)],[(5,1),(280963,1)],[(11,1),(331,1),(463,1)],[(5,2),(73943,1)],[(17,1),(134839,1)],[(89,1),(27271,1)],[(73,1),(33623,1)],[(5,2),(99527,1)]] (by decide +kernel)

private theorem base329 : Bounded 10105919 216482 :=
  check_sound [[(2,1),(7,2),(47,2)],[(2,1),(11,1),(53,1),(331,1)],[(7,1),(137,1),(673,1)],[(5,1),(11,1),(83,1),(163,1)]] (by decide +kernel)

private theorem base330 : Bounded 10105919 217800 :=
  check_sound [[(2,3),(3,2),(5,2),(11,2)],[(2,4),(109,1),(461,1)],[(71,1),(22189,1)]] (by decide +kernel)

private theorem base331 : Bounded 10105919 219122 :=
  check_sound [[(2,1),(331,2)],[(2,1),(164839,1)]] (by decide +kernel)

private theorem base332 : Bounded 10105919 220448 :=
  check_sound [[(2,5),(83,2)],[(2,1),(219649,1)],[(53,1),(12433,1)],[(5,1),(134287,1)],[(13,1),(61979,1)]] (by decide +kernel)

private theorem base333 : Bounded 10105919 221778 :=
  check_sound [[(2,1),(3,4),(37,2)],[(2,2),(5,1),(25537,1)],[(5,1),(214519,1)],[(37,1),(43,1),(809,1)],[(151,1),(8969,1)],[(7,1),(11,1),(17707,1)],[(59,1),(28813,1)],[(7,1),(31,2),(257,1)],[(7,1),(292793,1)],[(11,1),(73,1),(2917,1)],[(7,1),(370169,1)],[(19,1),(155861,1)],[(17,1),(29,1),(6323,1)],[(1399,1),(2441,1)]] (by decide +kernel)

private theorem base334 : Bounded 10105919 223112 :=
  check_sound [[(2,3),(167,2)],[(2,1),(7,1),(23,1),(1307,1)],[(19,2),(2087,1)]] (by decide +kernel)

private theorem base335 : Bounded 10105919 224450 :=
  check_sound [[(2,1),(5,2),(67,2)],[(2,3),(5,2),(13,1),(163,1)]] (by decide +kernel)

private theorem base336 : Bounded 10105919 225792 :=
  check_sound [[(2,9),(3,2),(7,2)],[(2,1),(269,1),(1409,1)],[(7,1),(241,1),(677,1)],[(179,1),(7333,1)]] (by decide +kernel)

private theorem base337 : Bounded 10105919 227138 :=
  check_sound [[(2,1),(337,2)],[(2,3),(5,1),(8543,1)],[(23,1),(67,1),(499,1)],[(131,1),(6229,1)],[(47,1),(17497,1)]] (by decide +kernel)

private theorem base338 : Bounded 10105919 228488 :=
  check_sound [[(2,3),(13,4)],[(2,1),(7,1),(33151,1)]] (by decide +kernel)

private theorem base339 : Bounded 10105919 229842 :=
  check_sound [[(2,1),(3,2),(113,2)],[(2,2),(11,1),(19,1),(601,1)]] (by decide +kernel)

private theorem base340 : Bounded 10105919 231200 :=
  check_sound [[(2,5),(5,2),(17,2)],[(2,1),(5,1),(59957,1)],[(11,1),(41,1),(2393,1)],[(5,2),(17,2),(167,1)],[(5,1),(131,1),(2441,1)]] (by decide +kernel)

private theorem base341 : Bounded 10105919 232562 :=
  check_sound [[(2,1),(11,2),(31,2)],[(2,1),(397,1),(499,1)],[(13,1),(19,1),(2417,1)],[(11,1),(61,1),(1009,1)],[(13,1),(57803,1)],[(5,1),(23,1),(31,1),(227,1)],[(7,1),(150089,1)],[(13,1),(92363,1)],[(5,1),(107,1),(2417,1)],[(59,1),(26557,1)],[(37,1),(43067,1)],[(13,1),(31,2),(131,1)],[(61,1),(67,1),(449,1)]] (by decide +kernel)

private theorem base342 : Bounded 10105919 233928 :=
  check_sound [[(2,3),(3,4),(19,2)],[(2,1),(345757,1)]] (by decide +kernel)

private theorem base343 : Bounded 10105919 235298 :=
  check_sound [[(2,1),(7,6)],[(2,1),(5,1),(41177,1)],[(251,1),(2953,1)]] (by decide +kernel)

private theorem base344 : Bounded 10105919 236672 :=
  check_sound [[(2,7),(43,2)],[(2,1),(19,1),(12703,1)]] (by decide +kernel)

private theorem base345 : Bounded 10105919 238050 :=
  check_sound [[(2,1),(3,2),(5,2),(23,2)],[(2,5),(17,1),(1229,1)],[(47,1),(59,1),(503,1)],[(569,1),(2551,1)],[(17,1),(41,1),(2087,1)],[(349,1),(4523,1)],[(89,1),(17791,1)],[(211,1),(7589,1)]] (by decide +kernel)

private theorem base346 : Bounded 10105919 239432 :=
  check_sound [[(2,3),(173,2)],[(2,3),(56443,1)],[(11,1),(19,1),(4051,1)],[(41,1),(23719,1)],[(491,1),(2029,1)]] (by decide +kernel)

private theorem base347 : Bounded 10105919 240818 :=
  check_sound [[(2,1),(347,2)],[(2,1),(5,1),(17,1),(2131,1)],[(7,1),(11,1),(8971,1)],[(11,1),(78301,1)]] (by decide +kernel)

private theorem base348 : Bounded 10105919 242208 :=
  check_sound [[(2,5),(3,2),(29,2)],[(2,2),(139,1),(1283,1)]] (by decide +kernel)

private theorem base349 : Bounded 10105919 243602 :=
  check_sound [[(2,1),(349,2)],[(2,2),(17,2),(317,1)]] (by decide +kernel)

private theorem base350 : Bounded 10105919 245000 :=
  check_sound [[(2,3),(5,4),(7,2)],[(2,1),(29,2),(397,1)],[(11,1),(94543,1)],[(83,1),(13669,1)],[(11,1),(139,1),(751,1)],[(1033,1),(1223,1)],[(5,1),(13,1),(19471,1)],[(13,1),(47,1),(2677,1)],[(5,1),(53,1),(6791,1)],[(29,1),(75883,1)],[(7,1),(325217,1)],[(1181,1),(2203,1)],[(7,1),(61,1),(6101,1)],[(67,1),(199,1),(227,1)],[(13,1),(97,1),(2459,1)],[(11,1),(306829,1)],[(173,1),(21283,1)],[(5,1),(31,1),(23893,1)]] (by decide +kernel)

private theorem base351 : Bounded 10105919 246402 :=
  check_sound [[(2,1),(3,6),(13,2)],[(2,3),(107,1),(701,1)],[(857,1),(1327,1)]] (by decide +kernel)

private theorem base352 : Bounded 10105919 247808 :=
  check_sound [[(2,11),(11,2)],[(2,1),(272317,1)],[(269,1),(3037,1)],[(11,2),(6779,1)]] (by decide +kernel)

private theorem base353 : Bounded 10105919 249218 :=
  check_sound [[(2,1),(353,2)],[(2,3),(46861,1)],[(509,1),(1381,1)]] (by decide +kernel)

private theorem base354 : Bounded 10105919 250632 :=
  check_sound [[(2,3),(3,2),(59,2)],[(2,1),(7,1),(31,1),(37,1),(43,1)],[(5,1),(17,1),(15107,1)],[(11,1),(19,1),(37,1),(211,1)],[(31,1),(47,1),(1327,1)],[(7,1),(11,1),(59,1),(449,1)],[(19,1),(136421,1)],[(7,1),(409,1),(953,1)],[(7,1),(47,1),(9511,1)],[(7,3),(23,1),(463,1)]] (by decide +kernel)

private theorem base355 : Bounded 10105919 252050 :=
  check_sound [[(2,1),(5,2),(71,2)],[(2,2),(11,1),(101,1),(107,1)],[(71,1),(13033,1)]] (by decide +kernel)

private theorem base356 : Bounded 10105919 253472 :=
  check_sound [[(2,5),(89,2)],[(2,2),(126173,1)]] (by decide +kernel)

private theorem base357 : Bounded 10105919 254898 :=
  check_sound [[(2,1),(3,2),(7,2),(17,2)],[(2,2),(5,1),(34123,1)]] (by decide +kernel)

private theorem base358 : Bounded 10105919 256328 :=
  check_sound [[(2,3),(179,2)],[(2,1),(13,1),(29,1),(641,1)]] (by decide +kernel)

private theorem base359 : Bounded 10105919 257762 :=
  check_sound [[(2,1),(359,2)],[(2,1),(193861,1)],[(5,1),(41,1),(2837,1)],[(5,2),(28607,1)],[(13,1),(68219,1)],[(31,1),(30809,1)],[(11,1),(47,1),(1907,1)],[(7,1),(13,2),(929,1)],[(109,1),(12491,1)],[(557,1),(2467,1)],[(439,1),(3137,1)],[(29,1),(47,1),(1013,1)],[(541,1),(2699,1)],[(7,1),(19,1),(11003,1)],[(17,1),(103567,1)],[(19,1),(59,1),(1663,1)],[(7,2),(40751,1)],[(17,1),(107,1),(1277,1)],[(17,1),(59,1),(2477,1)]] (by decide +kernel)

private theorem base360 : Bounded 10105919 259200 :=
  check_sound [[(2,7),(3,4),(5,2)],[(2,3),(119563,1)]] (by decide +kernel)

private theorem base361 : Bounded 10105919 260642 :=
  check_sound [[(2,1),(19,4)],[(2,1),(206341,1)],[(5,2),(11,1),(2251,1)],[(17,1),(49279,1)],[(367,1),(2417,1)],[(11,1),(41,1),(1973,1)],[(5,1),(11,1),(18089,1)],[(743,1),(1753,1)],[(5,2),(7,1),(7457,1)],[(17,1),(108799,1)],[(29,1),(67531,1)],[(13,1),(101,1),(1543,1)]] (by decide +kernel)

private theorem base362 : Bounded 10105919 262088 :=
  check_sound [[(2,3),(181,2)],[(2,6),(7,1),(1103,1)],[(419,1),(2677,1)]] (by decide +kernel)

private theorem base363 : Bounded 10105919 263538 :=
  check_sound [[(2,1),(3,2),(11,4)],[(2,1),(103,1),(3049,1)],[(11,1),(86509,1)]] (by decide +kernel)

private theorem base364 : Bounded 10105919 264992 :=
  check_sound [[(2,5),(7,2),(13,2)],[(2,8),(17,1),(151,1)],[(5,1),(279619,1)],[(19,1),(88301,1)],[(11,1),(31,1),(5179,1)],[(11,2),(17,1),(967,1)]] (by decide +kernel)

private theorem base365 : Bounded 10105919 266450 :=
  check_sound [[(2,1),(5,2),(73,2)],[(2,1),(277,1),(907,1)]] (by decide +kernel)

private theorem base366 : Bounded 10105919 267912 :=
  check_sound [[(2,3),(3,2),(61,2)],[(2,2),(223,1),(827,1)],[(307,1),(4229,1)]] (by decide +kernel)

private theorem base367 : Bounded 10105919 269378 :=
  check_sound [[(2,1),(367,2)],[(2,1),(5,1),(31,1),(1307,1)],[(19,2),(2087,1)]] (by decide +kernel)

private theorem base368 : Bounded 10105919 270848 :=
  check_sound [[(2,9),(23,2)],[(2,1),(41,1),(6899,1)]] (by decide +kernel)

private theorem base369 : Bounded 10105919 272322 :=
  check_sound [[(2,1),(3,4),(41,2)],[(2,3),(37,1),(2113,1)],[(29,1),(37,1),(1123,1)],[(641,1),(1999,1)],[(709,1),(1811,1)],[(13,1),(98963,1)],[(5,1),(277099,1)],[(29,1),(57331,1)],[(863,1),(1993,1)],[(5,1),(23,1),(71,1),(211,1)],[(5,1),(17,1),(19,1),(1361,1)],[(1283,1),(2293,1)],[(5,1),(7,1),(23,1),(3659,1)],[(1289,1),(3271,1)],[(13,1),(17,1),(71,1),(269,1)],[(1201,1),(4079,1)],[(13,1),(311,1),(1213,1)],[(113,1),(167,1),(281,1)],[(13,1),(97,1),(4283,1)],[(53,1),(110899,1)],[(47,2),(2711,1)],[(11,1),(19,1),(29287,1)],[(1327,1),(5297,1)],[(11,1),(13,1),(49201,1)],[(5,1),(499,1),(3313,1)],[(109,1),(197,1),(463,1)]] (by decide +kernel)

private theorem base370 : Bounded 10105919 273800 :=
  check_sound [[(2,3),(5,2),(37,2)],[(2,1),(327127,1)],[(13,2),(5807,1)],[(127,1),(8369,1)]] (by decide +kernel)

private theorem base371 : Bounded 10105919 275282 :=
  check_sound [[(2,1),(7,2),(53,2)],[(2,2),(122393,1)],[(11,1),(71,1),(1097,1)]] (by decide +kernel)

private theorem base372 : Bounded 10105919 276768 :=
  check_sound [[(2,5),(3,2),(31,2)],[(2,1),(406633,1)],[(53,1),(23017,1)],[(73,1),(17027,1)],[(257,1),(4903,1)],[(11,1),(115021,1)],[(827,1),(1669,1)],[(7,1),(251,1),(787,1)],[(373,1),(4259,1)]] (by decide +kernel)

private theorem base373 : Bounded 10105919 278258 :=
  check_sound [[(2,1),(373,2)],[(2,2),(23,1),(4549,1)]] (by decide +kernel)

private theorem base374 : Bounded 10105919 279752 :=
  check_sound [[(2,3),(11,2),(17,2)],[(2,4),(101,1),(379,1)]] (by decide +kernel)

private theorem base375 : Bounded 10105919 281250 :=
  check_sound [[(2,1),(3,2),(5,6)],[(2,2),(191,1),(997,1)],[(463,1),(2897,1)]] (by decide +kernel)

private theorem base376 : Bounded 10105919 282752 :=
  check_sound [[(2,7),(47,2)],[(2,1),(29,1),(9923,1)],[(23,1),(38833,1)],[(5,1),(7,1),(31,1),(859,1)],[(23,1),(79,1),(727,1)],[(11,1),(31,1),(4099,1)],[(823,1),(1913,1)],[(5,1),(7,1),(45061,1)],[(5,2),(241,1),(359,1)],[(7,1),(385817,1)],[(223,1),(13841,1)],[(23,1),(113,1),(1193,1)],[(13,1),(251291,1)],[(41,1),(53,1),(1619,1)],[(17,1),(216127,1)],[(71,1),(157,1),(349,1)],[(23,1),(331,1),(523,1)],[(19,1),(219749,1)],[(7,1),(67,1),(9371,1)],[(59,1),(86413,1)],[(11,1),(139,1),(3391,1)],[(61,1),(93419,1)],[(11,1),(73,1),(7213,1)],[(79,1),(131,1),(619,1)]] (by decide +kernel)

private theorem base377 : Bounded 10105919 284258 :=
  check_sound [[(2,1),(13,2),(29,2)],[(2,1),(47,1),(5087,1)],[(61,1),(12011,1)],[(19,2),(2063,1)],[(13,1),(241,1),(251,1)],[(5,2),(13,1),(37,1),(71,1)],[(1021,1),(1163,1)]] (by decide +kernel)

private theorem base378 : Bounded 10105919 285768 :=
  check_sound [[(2,3),(3,6),(7,2)],[(2,1),(7,1),(66751,1)],[(29,1),(55243,1)],[(73,2),(311,1)],[(5,1),(61,1),(5527,1)],[(5,1),(193,1),(2131,1)],[(7,1),(19,1),(47,1),(397,1)]] (by decide +kernel)

private theorem base379 : Bounded 10105919 287282 :=
  check_sound [[(2,1),(379,2)],[(2,1),(349,1),(619,1)],[(53,1),(71,1),(173,1)],[(11,2),(5591,1)],[(5,1),(148747,1)],[(19,1),(107,1),(439,1)],[(19,1),(50021,1)],[(11,1),(103,1),(883,1)],[(47,1),(23473,1)]] (by decide +kernel)

private theorem base380 : Bounded 10105919 288800 :=
  check_sound [[(2,5),(5,2),(19,2)],[(2,2),(186023,1)],[(61,1),(21347,1)],[(5,2),(11,1),(4813,1)],[(19,1),(94253,1)],[(7,2),(17,1),(31,1),(73,1)],[(7,2),(179,1),(277,1)],[(31,1),(92009,1)],[(7,1),(107,1),(3931,1)],[(7,1),(53,1),(9157,1)],[(5,1),(791251,1)],[(19,2),(13151,1)],[(1847,1),(2713,1)]] (by decide +kernel)

private theorem base381 : Bounded 10105919 290322 :=
  check_sound [[(2,1),(3,2),(127,2)],[(2,1),(317011,1)],[(5,1),(190207,1)],[(89,1),(12823,1)]] (by decide +kernel)

private theorem base382 : Bounded 10105919 291848 :=
  check_sound [[(2,3),(191,2)],[(2,1),(275047,1)],[(11,1),(75013,1)],[(17,1),(52951,1)],[(5,1),(19,1),(79,1),(127,1)],[(11,1),(13,2),(661,1)],[(13,1),(111827,1)]] (by decide +kernel)

private theorem base383 : Bounded 10105919 293378 :=
  check_sound [[(2,1),(383,2)],[(2,1),(17,1),(19,1),(683,1)],[(607,1),(1217,1)],[(131,1),(5653,1)],[(23,1),(37,1),(877,1)],[(5,1),(13,1),(97,1),(127,1)],[(5,1),(210739,1)],[(11,1),(71,1),(1619,1)]] (by decide +kernel)

private theorem base384 : Bounded 10105919 294912 :=
  check_sound [[(2,15),(3,2)],[(2,1),(425977,1)],[(239,1),(5347,1)],[(67,1),(19157,1)],[(13,1),(23,1),(4357,1)],[(11,1),(133117,1)],[(5,1),(319483,1)],[(17,1),(112759,1)]] (by decide +kernel)

private theorem base385 : Bounded 10105919 296450 :=
  check_sound [[(2,1),(5,2),(7,2),(11,2)],[(2,3),(88129,1)],[(43,1),(71,1),(433,1)],[(167,1),(8233,1)],[(151,1),(9161,1)],[(17,1),(81919,1)]] (by decide +kernel)

private theorem base386 : Bounded 10105919 297992 :=
  check_sound [[(2,3),(193,2)],[(2,2),(140411,1)],[(11,2),(8123,1)]] (by decide +kernel)

private theorem base387 : Bounded 10105919 299538 :=
  check_sound [[(2,1),(3,4),(43,2)],[(2,1),(343579,1)]] (by decide +kernel)

private theorem base388 : Bounded 10105919 301088 :=
  check_sound [[(2,5),(97,2)],[(2,2),(5,1),(29947,1)],[(5,1),(13,1),(37,1),(523,1)]] (by decide +kernel)

private theorem base389 : Bounded 10105919 302642 :=
  check_sound [[(2,1),(389,2)],[(2,2),(113783,1)]] (by decide +kernel)

private theorem base390 : Bounded 10105919 304200 :=
  check_sound [[(2,3),(3,2),(5,2),(13,2)],[(2,1),(29,1),(19073,1)],[(7,1),(127,1),(1931,1)],[(733,1),(2699,1)],[(31,1),(63929,1)]] (by decide +kernel)

private theorem base391 : Bounded 10105919 305762 :=
  check_sound [[(2,1),(17,2),(23,2)],[(2,7),(23,1),(173,1)],[(47,1),(139,1),(163,1)],[(11,1),(100189,1)],[(13,1),(23,1),(4021,1)],[(47,1),(28753,1)],[(283,1),(4877,1)],[(11,1),(125941,1)]] (by decide +kernel)

private theorem base392 : Bounded 10105919 307328 :=
  check_sound [[(2,7),(7,4)],[(2,1),(59,1),(6053,1)],[(269,1),(4051,1)],[(19,1),(71,1),(811,1)],[(19,2),(41,1),(79,1)]] (by decide +kernel)

private theorem base393 : Bounded 10105919 308898 :=
  check_sound [[(2,1),(3,2),(131,2)],[(2,1),(337213,1)]] (by decide +kernel)

private theorem base394 : Bounded 10105919 310472 :=
  check_sound [[(2,3),(197,2)],[(2,4),(13,1),(29,1),(97,1)],[(83,1),(15373,1)],[(5,1),(258283,1)],[(17,1),(91159,1)]] (by decide +kernel)

private theorem base395 : Bounded 10105919 312050 :=
  check_sound [[(2,1),(5,2),(79,2)],[(2,2),(281,1),(523,1)],[(5,5),(331,1)],[(1087,1),(1193,1)],[(1117,1),(1163,1)],[(109,1),(11939,1)],[(59,1),(113,1),(197,1)],[(151,1),(8969,1)],[(7,1),(11,1),(17707,1)],[(59,1),(28813,1)],[(7,1),(31,2),(257,1)],[(7,1),(292793,1)],[(11,1),(73,1),(2917,1)],[(7,1),(370169,1)],[(19,1),(155861,1)],[(17,1),(29,1),(6323,1)],[(1399,1),(2441,1)]] (by decide +kernel)

private theorem base396 : Bounded 10105919 313632 :=
  check_sound [[(2,5),(3,4),(11,2)],[(2,1),(506929,1)],[(29,1),(229,2)],[(307,1),(5147,1)]] (by decide +kernel)

private theorem base397 : Bounded 10105919 315218 :=
  check_sound [[(2,1),(397,2)],[(2,2),(5,1),(137,1),(173,1)]] (by decide +kernel)

private theorem base398 : Bounded 10105919 316808 :=
  check_sound [[(2,3),(199,2)],[(2,1),(11,2),(2467,1)],[(11,1),(89521,1)],[(281,1),(3823,1)]] (by decide +kernel)

private theorem base399 : Bounded 10105919 318402 :=
  check_sound [[(2,1),(3,2),(7,2),(19,2)],[(2,1),(423481,1)],[(5,1),(11,1),(23099,1)],[(23,1),(72313,1)],[(5,1),(31,1),(11197,1)],[(5,1),(7,1),(47,1),(1307,1)],[(991,1),(3041,1)],[(11,1),(274333,1)],[(1637,1),(2011,1)],[(5,1),(11,1),(59921,1)]] (by decide +kernel)

private theorem base400 : Bounded 10105919 320000 :=
  check_sound [[(2,9),(5,4)],[(2,1),(399481,1)],[(5,1),(239689,1)],[(29,1),(101,1),(491,1)]] (by decide +kernel)

private theorem base401 : Bounded 10105919 321602 :=
  check_sound [[(2,1),(401,2)],[(2,3),(61,1),(991,1)],[(11,1),(83869,1)],[(7,1),(61,1),(2357,1)],[(7,1),(167081,1)],[(5,1),(43,1),(6217,1)],[(73,1),(113,1),(199,1)],[(17,1),(61,1),(1627,1)],[(479,1),(3793,1)],[(491,1),(3709,1)]] (by decide +kernel)

private theorem base402 : Bounded 10105919 323208 :=
  check_sound [[(2,3),(3,2),(67,2)],[(2,1),(444307,1)],[(103,1),(12941,1)],[(7,1),(59,1),(3259,1)],[(17,1),(83,1),(1109,1)]] (by decide +kernel)

private theorem base403 : Bounded 10105919 324818 :=
  check_sound [[(2,1),(13,2),(31,2)],[(2,2),(17,1),(8017,1)],[(257,1),(3931,1)],[(5,1),(13,1),(15607,1)],[(107,1),(12253,1)]] (by decide +kernel)

private theorem base404 : Bounded 10105919 326432 :=
  check_sound [[(2,5),(101,2)],[(2,7),(11,1),(461,1)],[(977,1),(1447,1)]] (by decide +kernel)

private theorem base405 : Bounded 10105919 328050 :=
  check_sound [[(2,1),(3,8),(5,2)],[(2,2),(17,1),(43,1),(313,1)],[(5,1),(348163,1)],[(13,1),(37,1),(43,1),(101,1)],[(5,1),(477523,1)],[(19,1),(150797,1)],[(31,1),(271,1),(359,1)]] (by decide +kernel)

private theorem base406 : Bounded 10105919 329672 :=
  check_sound [[(2,3),(7,2),(29,2)],[(2,8),(2909,1)]] (by decide +kernel)

private theorem base407 : Bounded 10105919 331298 :=
  check_sound [[(2,1),(11,2),(37,2)],[(2,4),(13,1),(2699,1)],[(59,1),(19861,1)]] (by decide +kernel)

private theorem base408 : Bounded 10105919 332928 :=
  check_sound [[(2,7),(3,2),(17,2)],[(2,3),(23,1),(5531,1)]] (by decide +kernel)

private theorem base409 : Bounded 10105919 334562 :=
  check_sound [[(2,1),(409,2)],[(2,5),(79,1),(199,1)],[(127,1),(7937,1)],[(19,1),(53,1),(1009,1)]] (by decide +kernel)

private theorem base410 : Bounded 10105919 336200 :=
  check_sound [[(2,3),(5,2),(41,2)],[(2,1),(400597,1)]] (by decide +kernel)

private theorem base411 : Bounded 10105919 337842 :=
  check_sound [[(2,1),(3,2),(137,2)],[(2,2),(83,1),(2221,1)],[(5,1),(17,1),(19,1),(809,1)],[(29,1),(60331,1)],[(19,1),(95261,1)],[(7,1),(47,1),(5791,1)],[(17,1),(41,1),(3191,1)],[(13,2),(109,1),(131,1)]] (by decide +kernel)

private theorem base412 : Bounded 10105919 339488 :=
  check_sound [[(2,5),(103,2)],[(2,1),(19,1),(17761,1)],[(577,1),(1847,1)],[(23,1),(46441,1)],[(13,1),(83,1),(1033,1)],[(67,1),(18149,1)],[(227,1),(5437,1)],[(601,1),(2063,1)],[(11,1),(13,1),(8689,1)],[(1117,1),(1307,1)],[(443,1),(3301,1)],[(7,1),(209441,1)],[(5,1),(335107,1)]] (by decide +kernel)

private theorem base413 : Bounded 10105919 341138 :=
  check_sound [[(2,1),(7,2),(59,2)],[(2,1),(5,1),(151,1),(401,1)],[(659,1),(1669,1)],[(7,1),(157457,1)]] (by decide +kernel)

private theorem base414 : Bounded 10105919 342792 :=
  check_sound [[(2,3),(3,4),(23,2)],[(2,1),(19,1),(61,1),(433,1)]] (by decide +kernel)

private theorem base415 : Bounded 10105919 344450 :=
  check_sound [[(2,1),(5,2),(83,2)],[(2,3),(103,1),(787,1)]] (by decide +kernel)

private theorem base416 : Bounded 10105919 346112 :=
  check_sound [[(2,11),(13,2)],[(2,3),(283,1),(331,1)]] (by decide +kernel)

private theorem base417 : Bounded 10105919 347778 :=
  check_sound [[(2,1),(3,2),(139,2)],[(2,1),(11,1),(34499,1)],[(11,1),(112909,1)],[(547,1),(2477,1)],[(17,1),(23,2),(151,1)],[(83,1),(18229,1)],[(37,1),(41387,1)],[(173,1),(9091,1)],[(7,1),(226001,1)],[(5,1),(11,1),(71,1),(463,1)],[(5,3),(7,1),(2749,1)]] (by decide +kernel)

private theorem base418 : Bounded 10105919 349448 :=
  check_sound [[(2,3),(11,2),(19,2)],[(2,1),(380047,1)]] (by decide +kernel)

private theorem base419 : Bounded 10105919 351122 :=
  check_sound [[(2,1),(419,2)],[(2,1),(23,2),(499,1)],[(11,1),(73,1),(1033,1)],[(101,1),(9091,1)],[(23,1),(61,1),(661,1)],[(5,1),(19,1),(10369,1)],[(13,1),(95723,1)],[(5,1),(433,1),(619,1)]] (by decide +kernel)

private theorem base420 : Bounded 10105919 352800 :=
  check_sound [[(2,5),(3,2),(5,2),(7,2)],[(2,2),(361793,1)],[(853,1),(2969,1)]] (by decide +kernel)

private theorem base421 : Bounded 10105919 354482 :=
  check_sound [[(2,1),(421,2)],[(2,2),(19,1),(7013,1)],[(11,1),(89269,1)],[(13,1),(19,1),(4337,1)]] (by decide +kernel)

private theorem base422 : Bounded 10105919 356168 :=
  check_sound [[(2,3),(211,2)],[(2,1),(113,1),(2969,1)]] (by decide +kernel)

private theorem base423 : Bounded 10105919 357858 :=
  check_sound [[(2,1),(3,4),(47,2)],[(2,1),(5,1),(81929,1)],[(7,1),(457,1),(461,1)],[(19,1),(41,2),(53,1)],[(71,1),(26209,1)],[(13,1),(17,1),(8539,1)]] (by decide +kernel)

private theorem base424 : Bounded 10105919 359552 :=
  check_sound [[(2,7),(53,2)],[(2,4),(103,1),(443,1)],[(5,1),(67,1),(4273,1)],[(7,1),(23,1),(10831,1)],[(1283,1),(1621,1)],[(7,2),(19,1),(2237,1)],[(43,1),(59333,1)],[(5,1),(19,1),(27481,1)],[(83,1),(39733,1)],[(5,1),(667531,1)],[(569,1),(7039,1)],[(7,1),(17,1),(33721,1)],[(23,1),(211129,1)]] (by decide +kernel)

private theorem base425 : Bounded 10105919 361250 :=
  check_sound [[(2,1),(5,4),(17,2)],[(2,2),(5,2),(7193,1)],[(19,1),(82163,1)],[(11,1),(31,1),(61,1),(79,1)],[(11,1),(173149,1)],[(73,1),(28463,1)],[(5,1),(7,1),(11,1),(5471,1)]] (by decide +kernel)

private theorem base426 : Bounded 10105919 362952 :=
  check_sound [[(2,3),(3,2),(71,2)],[(2,1),(73,1),(6829,1)]] (by decide +kernel)

private theorem base427 : Bounded 10105919 364658 :=
  check_sound [[(2,1),(7,2),(61,2)],[(2,2),(43,1),(3761,1)],[(5,1),(29,1),(61,1),(131,1)],[(251,1),(5869,1)],[(41,1),(109,1),(331,1)],[(29,1),(227,1),(233,1)],[(443,1),(3613,1)],[(5,1),(320923,1)],[(47,1),(53,1),(773,1)],[(7,3),(5849,1)],[(17,1),(59,1),(2333,1)],[(103,1),(24473,1)],[(5,1),(23,1),(22133,1)],[(5,1),(637459,1)]] (by decide +kernel)

private theorem base428 : Bounded 10105919 366368 :=
  check_sound [[(2,5),(107,2)],[(2,1),(5,1),(11,1),(6619,1)],[(761,1),(1879,1)]] (by decide +kernel)

private theorem base429 : Bounded 10105919 368082 :=
  check_sound [[(2,1),(3,2),(11,2),(13,2)],[(2,2),(5,1),(31,1),(1531,1)],[(139,1),(14813,1)],[(773,1),(2683,1)],[(5,1),(29,1),(14327,1)],[(157,1),(16427,1)],[(97,1),(26759,1)]] (by decide +kernel)

private theorem base430 : Bounded 10105919 369800 :=
  check_sound [[(2,3),(5,2),(43,2)],[(2,2),(337,1),(653,1)],[(733,1),(2111,1)]] (by decide +kernel)

private theorem base431 : Bounded 10105919 371522 :=
  check_sound [[(2,1),(431,2)],[(2,1),(23,1),(12143,1)],[(13,1),(103,1),(653,1)],[(19,1),(23,1),(2179,1)]] (by decide +kernel)

private theorem base432 : Bounded 10105919 373248 :=
  check_sound [[(2,9),(3,6)],[(2,1),(7,1),(79867,1)],[(7,2),(39119,1)],[(17,1),(29,1),(4523,1)],[(43,1),(56813,1)],[(5,1),(263,1),(1901,1)],[(137,1),(21991,1)],[(5,1),(71,1),(83,1),(103,1)],[(19,1),(307,1),(647,1)]] (by decide +kernel)

private theorem base433 : Bounded 10105919 374978 :=
  check_sound [[(2,1),(433,2)],[(2,3),(19,1),(3709,1)],[(109,1),(10211,1)]] (by decide +kernel)

private theorem base434 : Bounded 10105919 376712 :=
  check_sound [[(2,3),(7,2),(31,2)],[(2,1),(17,1),(24971,1)],[(7,1),(19,1),(10139,1)],[(619,1),(2621,1)],[(193,1),(8423,1)],[(5,1),(7,1),(53,1),(881,1)],[(17,1),(89,1),(1511,1)]] (by decide +kernel)

private theorem base435 : Bounded 10105919 378450 :=
  check_sound [[(2,1),(3,2),(5,2),(29,2)],[(2,1),(7,1),(75217,1)]] (by decide +kernel)

private theorem base436 : Bounded 10105919 380192 :=
  check_sound [[(2,5),(109,2)],[(2,3),(89,1),(1061,1)]] (by decide +kernel)

private theorem base437 : Bounded 10105919 381938 :=
  check_sound [[(2,1),(19,2),(23,2)],[(2,1),(53,1),(67,1),(89,1)],[(19,1),(52181,1)]] (by decide +kernel)

private theorem base438 : Bounded 10105919 383688 :=
  check_sound [[(2,3),(3,2),(73,2)],[(2,4),(7,1),(23,1),(409,1)],[(7,1),(348617,1)],[(41,1),(68023,1)],[(107,1),(26701,1)],[(5,1),(11,1),(52433,1)],[(7,1),(539321,1)],[(5,2),(172583,1)],[(11,1),(43,1),(11311,1)],[(5,1),(1194547,1)]] (by decide +kernel)

private theorem base439 : Bounded 10105919 385442 :=
  check_sound [[(2,1),(439,2)],[(2,1),(289741,1)],[(5,2),(7,1),(4967,1)],[(7,1),(37,1),(67,1),(71,1)],[(13,2),(8807,1)],[(11,1),(23,2),(277,1)],[(23,1),(80209,1)]] (by decide +kernel)

private theorem base440 : Bounded 10105919 387200 :=
  check_sound [[(2,7),(5,2),(11,2)],[(2,2),(67,1),(3923,1)]] (by decide +kernel)

private theorem base441 : Bounded 10105919 388962 :=
  check_sound [[(2,1),(3,4),(7,4)],[(2,1),(127,1),(4003,1)],[(5,1),(37,1),(8311,1)],[(5,1),(11,1),(34457,1)],[(5,2),(7,1),(14177,1)]] (by decide +kernel)

private theorem base442 : Bounded 10105919 390728 :=
  check_sound [[(2,3),(13,2),(17,2)],[(2,1),(41,1),(43,1),(239,1)]] (by decide +kernel)

private theorem base443 : Bounded 10105919 392498 :=
  check_sound [[(2,1),(443,2)],[(2,1),(295039,1)],[(769,1),(1151,1)],[(367,1),(2417,1)],[(11,1),(41,1),(1973,1)],[(5,1),(11,1),(18089,1)],[(743,1),(1753,1)],[(5,2),(7,1),(7457,1)],[(17,1),(108799,1)],[(29,1),(67531,1)],[(13,1),(101,1),(1543,1)]] (by decide +kernel)

private theorem base444 : Bounded 10105919 394272 :=
  check_sound [[(2,5),(3,2),(37,2)],[(2,2),(31,1),(9293,1)],[(5,1),(233,1),(1787,1)],[(193,1),(13007,1)],[(29,1),(173,1),(503,1)]] (by decide +kernel)

private theorem base445 : Bounded 10105919 396050 :=
  check_sound [[(2,1),(5,2),(89,2)],[(2,1),(372511,1)],[(5,1),(223507,1)],[(29,1),(131,1),(353,1)],[(19,1),(89,1),(829,1)],[(13,1),(41,1),(2803,1)],[(13,1),(126827,1)]] (by decide +kernel)

private theorem base446 : Bounded 10105919 397832 :=
  check_sound [[(2,3),(223,2)],[(2,1),(7,1),(13,1),(23,1),(179,1)],[(569,1),(2551,1)],[(17,1),(41,1),(2087,1)],[(349,1),(4523,1)],[(89,1),(17791,1)],[(211,1),(7589,1)]] (by decide +kernel)

private theorem base447 : Bounded 10105919 399618 :=
  check_sound [[(2,1),(3,2),(149,2)],[(2,3),(108961,1)],[(167,1),(9787,1)],[(13,1),(126491,1)]] (by decide +kernel)

private theorem base448 : Bounded 10105919 401408 :=
  check_sound [[(2,13),(7,2)],[(2,1),(5,1),(93383,1)],[(19,1),(88469,1)]] (by decide +kernel)

private theorem base449 : Bounded 10105919 403202 :=
  check_sound [[(2,1),(449,2)],[(2,3),(17,1),(4457,1)],[(23,1),(59,1),(887,1)],[(13,1),(19,1),(31,1),(167,1)]] (by decide +kernel)

private theorem base450 : Bounded 10105919 405000 :=
  check_sound [[(2,3),(3,4),(5,4)],[(2,1),(7,1),(19,1),(73,2)]] (by decide +kernel)

end SigmaOrbit409
open SigmaOrbit409

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro m h₁ h₂ h₃
  refine ⟨10105919, ?_⟩
  change Bounded 10105919 (2*m^2)
  clear h₃
  interval_cases m
  · exact base301
  · exact base302
  · exact base303
  · exact base304
  · exact base305
  · exact base306
  · exact base307
  · exact base308
  · exact base309
  · exact base310
  · exact base311
  · exact base312
  · exact base313
  · exact base314
  · exact base315
  · exact base316
  · exact base317
  · exact base318
  · exact base319
  · exact base320
  · exact base321
  · exact base322
  · exact base323
  · exact base324
  · exact base325
  · exact base326
  · exact base327
  · exact base328
  · exact base329
  · exact base330
  · exact base331
  · exact base332
  · exact base333
  · exact base334
  · exact base335
  · exact base336
  · exact base337
  · exact base338
  · exact base339
  · exact base340
  · exact base341
  · exact base342
  · exact base343
  · exact base344
  · exact base345
  · exact base346
  · exact base347
  · exact base348
  · exact base349
  · exact base350
  · exact base351
  · exact base352
  · exact base353
  · exact base354
  · exact base355
  · exact base356
  · exact base357
  · exact base358
  · exact base359
  · exact base360
  · exact base361
  · exact base362
  · exact base363
  · exact base364
  · exact base365
  · exact base366
  · exact base367
  · exact base368
  · exact base369
  · exact base370
  · exact base371
  · exact base372
  · exact base373
  · exact base374
  · exact base375
  · exact base376
  · exact base377
  · exact base378
  · exact base379
  · exact base380
  · exact base381
  · exact base382
  · exact base383
  · exact base384
  · exact base385
  · exact base386
  · exact base387
  · exact base388
  · exact base389
  · exact base390
  · exact base391
  · exact base392
  · exact base393
  · exact base394
  · exact base395
  · exact base396
  · exact base397
  · exact base398
  · exact base399
  · exact base400
  · exact base401
  · exact base402
  · exact base403
  · exact base404
  · exact base405
  · exact base406
  · exact base407
  · exact base408
  · exact base409
  · exact base410
  · exact base411
  · exact base412
  · exact base413
  · exact base414
  · exact base415
  · exact base416
  · exact base417
  · exact base418
  · exact base419
  · exact base420
  · exact base421
  · exact base422
  · exact base423
  · exact base424
  · exact base425
  · exact base426
  · exact base427
  · exact base428
  · exact base429
  · exact base430
  · exact base431
  · exact base432
  · exact base433
  · exact base434
  · exact base435
  · exact base436
  · exact base437
  · exact base438
  · exact base439
  · exact base440
  · exact base441
  · exact base442
  · exact base443
  · exact base444
  · exact base445
  · exact base446
  · exact base447
  · exact base448
  · exact base449
  · exact base450
