import OMAReductions.R_oeis_a247834_R2_H3_R1_H2_R1
import Mathlib

/-! Larger mixed cubes for candidate ranks from 301 through 600. -/

-- Step oeis-a247834.R2.H3.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: GPT-6 (four-factor bound, mixed cubes and kernel certificates)
-- Credit: @OriRune (statement)
-- Source: https://oeis.org/A247834
-- Source: https://oeis.org/A247393
-- Source: https://oeis.org/A247394
-- Credit: @i-qedaudit (rank_eq and mixed_cube_class)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/187689#reductions/oeis-a247834.R2.lean
-- Credit: @walterreade (interval)
-- Source: https://lefttosolve.com/r/156789
-- Credit: @charlesbreeze (adapted factorial sieve)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/411992

open OMA.S_oeis_a247834 OMA.R_oeis_a247834_R2

namespace MixedCubes

-- In this range every composite has a factor at most 90.
private def fac := 1485715964481761497309522733620825737885569961284688766942216863704985393094065876545992131370884059645617234469978112000000000000000000000
private lemma testPrime (n : ℕ) (lo : 90 < n) (hi : n ≤ 8000) :
    Nat.gcd n fac = 1 ↔ n.Prime := by
  rw [show fac = Nat.factorial 90 by decide +kernel, ← Nat.coprime_iff_gcd_eq_one]
  refine ⟨fun h => ?_, fun hp => hp.coprime_factorial_of_lt lo⟩
  rw [Nat.coprime_factorial_iff (by omega)] at h
  by_contra hp
  have := Nat.minFac_sq_le_self (by omega : 0 < n) hp
  nlinarith

private def sieve (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => Nat.add (sieve m i) (Nat.div 1 (Nat.gcd (Nat.add (Nat.add m i) 1) fac))

private lemma advance (m i : ℕ) (lo : 90 ≤ m) (hi : m+i ≤ 8000) :
    m.primeCounting + sieve m i = (m+i).primeCounting := by
  induction i with
  | zero => simp [sieve]
  | succ i ih =>
    have step : Nat.primeCounting (m+i+1) =
        Nat.primeCounting (m+i) + (if Nat.Prime (m+i+1) then 1 else 0) :=
      Nat.count_succ Nat.Prime (m+i+1)
    rw [← Nat.add_assoc, step, sieve]
    change m.primeCounting + (sieve m i + 1 / Nat.gcd (m+i+1) fac) = _
    rw [← Nat.add_assoc, ih (by omega)]
    congr 1
    have prime := testPrime (m+i+1) (by omega) (by omega)
    split_ifs with e
    · rw [prime.mpr e, Nat.div_one]
    · have ne := mt prime.mp e
      have := Nat.gcd_pos_of_pos_left fac (show 0 < m+i+1 by omega)
      exact Nat.div_eq_of_lt (by omega)

-- Verify all block boundaries once so each witness needs at most 99 sieve steps.
private def start (i : ℕ) : ℕ :=
  [24,42,61,77,93,107,124,138,154,166,181,195,209,221,237,250,263,278,290,300,316,327,340,355,367,376,391,405,418,429,442,451,462,477,487,502,514,526,539,550,562,574,589,597,609,620,633,644,654,667,680,691,701,710,725,737,749,759,775,783,794,804,818,833,841,852,862,873,886,898,909,918,929,938,949,964,975,986,997,1006][i]?.getD 0

set_option maxRecDepth 16384 in
private lemma start_exact (i : ℕ) (hi : i ≤ 79) :
    start i = (90 + i*100).primeCounting := by
  have steps : (List.range 79).all (fun i =>
      decide (start (i+1) = start i + sieve (90+i*100) 100)) = true := by decide +kernel
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    have e := List.all_eq_true.mp steps i (List.mem_range.mpr (by omega))
    have h := of_decide_eq_true e
    rw [h, ih (by omega), advance _ _ (by omega) (by omega)]
    congr 1
    omega

private def count (n : ℕ) := start ((n-90)/100) + sieve (90+(n-90)/100*100) ((n-90)%100)

private lemma count_exact (n : ℕ) (lo : 90 ≤ n) (hi : n ≤ 8000) :
    count n = n.primeCounting := by
  have e : 90+(n-90)/100*100+(n-90)%100 = n := by omega
  unfold count
  rw [start_exact _ (by omega), advance _ _ (by omega) (by omega), e]

private lemma product_floor (L : List ℕ) (p : ℕ) (h : ∀ x ∈ L, p ≤ x) :
    p ^ L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

-- Four factors force the least prime below 90. The initial cap first
-- gives 1450, then the exact prime count makes the square root below 8000.
set_option maxRecDepth 16384 in
private lemma small {m k : ℕ} (hm : m ∈ candidates k) (h : k ≤ 600)
    (cap : m < max (64^7) (64*k^3)) (many : 4 ≤ m.primeFactorsList.length) :
    (m.minFac - 1).primeCounting ≤ 23 := by
  have hm1 := hm.1
  have four : m.minFac ^ 4 ≤ m := by
    refine (Nat.pow_le_pow_right (Nat.minFac_pos m) many).trans ?_
    refine le_trans (b := m.primeFactorsList.prod) ?_ (Nat.prod_primeFactorsList (show m ≠ 0 by omega)).le
    exact product_floor _ _ fun p hp =>
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
        (Nat.dvd_of_mem_primeFactorsList hp)
  have weak : m.minFac < 1450 := by
    by_contra! large
    have q := Nat.pow_le_pow_left large 4
    have h3 := Nat.pow_le_pow_left h 3
    omega
  have old := Nat.monotone_primeCounting (show m.minFac - 1 ≤ 1450 by omega)
  have e : (1450 : ℕ).primeCounting = 229 := by
    rw [← count_exact _ (by decide) (by decide)]
    decide +kernel
  have e' : (8000 : ℕ).primeCounting = 1007 := by
    rw [← count_exact _ (by decide) (by decide)]
    decide +kernel
  have rank := hm.2.2.2.1
  rw [rank_eq hm.2.2.1] at rank
  have root : m.sqrt < 8000 := by
    by_contra! h'
    have := Nat.monotone_primeCounting h'
    omega
  have p : m.minFac ≤ 90 := by
    have bound := Nat.sqrt_lt'.mp root
    by_contra! high
    have := Nat.pow_le_pow_left (show 91 ≤ m.minFac by omega) 4
    omega
  have ne : m.minFac ≠ 90 := by
    have hp := Nat.minFac_prime (show m ≠ 1 by omega)
    intro e90
    rw [e90] at hp
    exact (by decide : ¬ Nat.Prime 90) hp
  exact (Nat.monotone_primeCounting (show m.minFac - 1 ≤ 88 by omega)).trans (by decide +kernel)

private def valid (k p q s : ℕ) : Bool :=
  decide (Nat.gcd p fac = 1 ∧ Nat.gcd q fac = 1 ∧ q ≤ 8000 ∧ 91 ≤ p ∧ p ≤ q ∧
    p ≤ s ∧ s ≤ 8000 ∧ s^2 ≤ p^2*q ∧ p^2*q < (s+1)^2 ∧
    count s = k + count (p-1) ∧ 23 < count (p-1))

private def check : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | k, (p,q,s)::tail => valid k p q s && check (k+1) tail

private def Found (k : ℕ) := ∃ p q s, valid k p q s = true

private lemma read (k : ℕ) (L : List (ℕ × ℕ × ℕ)) (h : check k L = true) :
    ∀ i, k ≤ i → i < k + L.length → Found i := by
  induction L generalizing k with
  | nil => simp; omega
  | cons pq L ih =>
    obtain ⟨p,q,s⟩ := pq
    rw [check, Bool.and_eq_true] at h
    intro i lo hi
    rw [List.length_cons] at hi
    rcases lo.eq_or_lt with rfl|lt
    · exact ⟨p,q,s,h.1⟩
    · exact ih _ h.2 _ lt (by omega)

set_option maxRecDepth 16384 in
private lemma part301 (k : ℕ) (lo : 301 ≤ k) (hi : k < 321) : Found k := by
  exact read 301 [(101,461,2168), (97,499,2166), (97,509,2188), (101,479,2210), (103,467,2225), (97,521,2214), (101,491,2238), (107,443,2252), (103,479,2254), (101,499,2256), (97,541,2256), (97,547,2268), (101,509,2278), (127,337,2331), (107,461,2297), (97,557,2289), (101,521,2305), (97,563,2301), (109,463,2345), (97,569,2313)]
    (by decide +kernel) k lo hi

set_option maxRecDepth 16384 in
private lemma part321 (k : ℕ) (lo : 321 ≤ k) (hi : k < 341) : Found k := by
  exact read 321 [(109,467,2355), (167,211,2425), (101,541,2349), (97,587,2350), (101,547,2362), (97,593,2362), (97,599,2374), (97,601,2377), (101,557,2383), (103,541,2395), (97,607,2389), (101,569,2409), (97,613,2401), (97,619,2413), (101,577,2426), (97,631,2436), (103,569,2456), (101,587,2447), (97,641,2455), (97,643,2459)]
    (by decide +kernel) k lo hi

set_option maxRecDepth 16384 in
private lemma part341 (k : ℕ) (lo : 341 ≤ k) (hi : k < 361) : Found k := by
  exact read 341 [(97,647,2467), (101,607,2488), (97,653,2478), (97,673,2516), (97,677,2523), (97,683,2535), (103,613,2550), (107,577,2570), (97,691,2549), (101,641,2557), (97,701,2568), (97,709,2582), (101,661,2596), (97,719,2600), (97,727,2615), (101,677,2627), (97,733,2626), (97,739,2636), (109,601,2672), (97,751,2658)]
    (by decide +kernel) k lo hi

set_option maxRecDepth 16384 in
private lemma part361 (k : ℕ) (lo : 361 ≤ k) (hi : k < 381) : Found k := by
  exact read 361 [(103,673,2672), (97,757,2668), (97,761,2675), (109,613,2698), (103,683,2691), (101,709,2689), (97,769,2689), (97,773,2696), (101,719,2708), (107,647,2721), (103,701,2727), (101,727,2723), (97,787,2721), (101,733,2734), (97,797,2738), (103,719,2761), (101,743,2753), (97,809,2758), (101,757,2778), (97,821,2779)]
    (by decide +kernel) k lo hi

set_option maxRecDepth 16384 in
private lemma part381 (k : ℕ) (lo : 381 ≤ k) (hi : k < 401) : Found k := by
  exact read 381 [(97,827,2789), (97,829,2792), (103,743,2807), (101,773,2808), (97,839,2809), (97,853,2832), (113,643,2865), (97,857,2839), (97,863,2849), (103,773,2863), (101,809,2872), (97,877,2872), (97,881,2879), (97,887,2888), (101,827,2904), (107,751,2932), (101,839,2925), (97,907,2921), (97,911,2927), (97,919,2940)]
    (by decide +kernel) k lo hi

set_option maxRecDepth 16384 in
private lemma part401 (k : ℕ) (lo : 401 ≤ k) (hi : k < 421) : Found k := by
  exact read 401 [(97,929,2956), (101,863,2967), (103,839,2983), (97,937,2969), (97,941,2975), (101,883,3001), (113,727,3046), (97,967,3016), (97,971,3022), (97,977,3031), (101,907,3041), (97,983,3041), (97,991,3053), (97,997,3062), (107,839,3099), (97,1009,3081), (97,1013,3087), (97,1019,3096), (97,1031,3114), (103,929,3139)]
    (by decide +kernel) k lo hi

set_option maxRecDepth 16384 in
private lemma part421 (k : ℕ) (lo : 421 ≤ k) (hi : k < 441) : Found k := by
  exact read 421 [(97,1039,3126), (97,1049,3141), (103,947,3169), (101,991,3179), (97,1069,3171), (101,997,3189), (127,647,3230), (97,1087,3198), (97,1091,3203), (97,1097,3212), (101,1019,3224), (97,1103,3221), (97,1109,3230), (101,1039,3255), (107,937,3275), (103,1009,3271), (97,1129,3259), (97,1151,3290), (101,1069,3302), (127,691,3338)]
    (by decide +kernel) k lo hi

set_option maxRecDepth 16384 in
private lemma part441 (k : ℕ) (lo : 441 ≤ k) (hi : k < 461) : Found k := by
  exact read 441 [(97,1163,3307), (109,937,3336), (97,1171,3319), (101,1087,3329), (101,1091,3336), (97,1181,3333), (101,1103,3354), (97,1193,3350), (101,1109,3363), (97,1201,3361), (101,1117,3375), (97,1213,3378), (101,1129,3393), (97,1223,3392), (97,1237,3411), (97,1249,3428), (97,1259,3441), (107,1049,3465), (107,1051,3468), (107,1061,3485)]
    (by decide +kernel) k lo hi

set_option maxRecDepth 16384 in
private lemma part461 (k : ℕ) (lo : 461 ≤ k) (hi : k < 481) : Found k := by
  exact read 461 [(97,1277,3466), (101,1181,3470), (97,1279,3469), (97,1297,3493), (97,1303,3501), (101,1213,3517), (97,1319,3522), (101,1223,3532), (103,1181,3539), (97,1327,3533), (101,1231,3543), (101,1237,3552), (103,1201,3569), (101,1249,3569), (107,1123,3585), (97,1361,3578), (101,1259,3583), (97,1367,3586), (97,1373,3594), (103,1237,3622)]
    (by decide +kernel) k lo hi

set_option maxRecDepth 16384 in
private lemma part481 (k : ℕ) (lo : 481 ≤ k) (hi : k < 501) : Found k := by
  exact read 481 [(101,1283,3617), (101,1289,3626), (97,1399,3628), (101,1297,3637), (97,1409,3641), (101,1319,3668), (97,1423,3659), (97,1433,3671), (101,1327,3679), (97,1439,3679), (97,1451,3694), (97,1453,3697), (97,1459,3705), (101,1361,3726), (97,1471,3720), (97,1481,3732), (97,1483,3735), (97,1487,3740), (107,1249,3781), (101,1399,3777)]
    (by decide +kernel) k lo hi

set_option maxRecDepth 16384 in
private lemma part501 (k : ℕ) (lo : 501 ≤ k) (hi : k < 521) : Found k := by
  exact read 501 [(97,1511,3770), (97,1523,3785), (97,1531,3795), (101,1423,3809), (97,1543,3810), (97,1553,3822), (97,1559,3829), (97,1567,3839), (107,1307,3868), (101,1459,3857), (97,1579,3854), (97,1597,3876), (101,1481,3886), (97,1601,3881), (97,1609,3890), (103,1447,3918), (97,1627,3912), (103,1451,3923), (101,1511,3926), (97,1637,3924)]
    (by decide +kernel) k lo hi

set_option maxRecDepth 16384 in
private lemma part521 (k : ℕ) (lo : 521 ≤ k) (hi : k < 541) : Found k := by
  exact read 521 [(101,1523,3941), (103,1471,3950), (101,1531,3951), (97,1657,3948), (101,1567,3998), (97,1693,3991), (101,1571,4003), (109,1361,4021), (97,1709,4009), (107,1423,4036), (103,1531,4030), (97,1721,4024), (97,1733,4038), (101,1609,4051), (97,1747,4054), (97,1753,4061), (101,1637,4086), (97,1777,4088), (107,1481,4117), (97,1783,4095)]
    (by decide +kernel) k lo hi

set_option maxRecDepth 16384 in
private lemma part541 (k : ℕ) (lo : 541 ≤ k) (hi : k < 561) : Found k := by
  exact read 541 [(97,1787,4100), (97,1801,4116), (97,1811,4127), (103,1619,4144), (103,1627,4154), (97,1823,4141), (103,1637,4167), (101,1697,4160), (97,1847,4168), (97,1861,4184), (97,1877,4202), (97,1889,4215), (101,1747,4221), (103,1693,4238), (97,1901,4229), (97,1907,4235), (97,1913,4242), (101,1777,4257), (109,1543,4281), (101,1783,4264)]
    (by decide +kernel) k lo hi

set_option maxRecDepth 16384 in
private lemma part561 (k : ℕ) (lo : 561 ≤ k) (hi : k < 581) : Found k := by
  exact read 561 [(97,1931,4262), (103,1733,4287), (97,1949,4282), (97,1951,4284), (101,1811,4298), (97,1973,4308), (97,1993,4330), (101,1847,4340), (97,2003,4341), (97,2011,4349), (101,1867,4364), (97,2027,4367), (97,2039,4380), (97,2053,4395), (97,2063,4405), (97,2069,4412), (101,1931,4438), (97,2081,4424), (97,2099,4444), (103,1873,4457)]
    (by decide +kernel) k lo hi

set_option maxRecDepth 16384 in
private lemma part581 (k : ℕ) (lo : 581 ≤ k) (hi : k < 601) : Found k := by
  exact read 581 [(97,2111,4456), (97,2113,4458), (97,2129,4475), (101,1973,4486), (97,2137,4484), (97,2153,4500), (97,2161,4509), (107,1787,4523), (101,2003,4520), (101,2011,4529), (97,2179,4527), (101,2029,4549), (97,2203,4552), (97,2213,4563), (97,2221,4571), (97,2237,4587), (97,2243,4593), (97,2251,4602), (97,2267,4618), (97,2273,4624)]
    (by decide +kernel) k lo hi

private lemma found (k : ℕ) (lo : 300 < k) (hi : k ≤ 600) : Found k := by
  by_cases h321 : k < 321
  · exact part301 k (by omega) h321
  by_cases h341 : k < 341
  · exact part321 k (by omega) h341
  by_cases h361 : k < 361
  · exact part341 k (by omega) h361
  by_cases h381 : k < 381
  · exact part361 k (by omega) h381
  by_cases h401 : k < 401
  · exact part381 k (by omega) h401
  by_cases h421 : k < 421
  · exact part401 k (by omega) h421
  by_cases h441 : k < 441
  · exact part421 k (by omega) h441
  by_cases h461 : k < 461
  · exact part441 k (by omega) h461
  by_cases h481 : k < 481
  · exact part461 k (by omega) h481
  by_cases h501 : k < 501
  · exact part481 k (by omega) h501
  by_cases h521 : k < 521
  · exact part501 k (by omega) h521
  by_cases h541 : k < 541
  · exact part521 k (by omega) h541
  by_cases h561 : k < 561
  · exact part541 k (by omega) h561
  by_cases h581 : k < 581
  · exact part561 k (by omega) h581
  exact part581 k (by omega) (by omega)

end MixedCubes

open MixedCubes

theorem OMA.solution : OMA.R_oeis_a247834_R2_H3_R1_H2_R1.H1 := by
  intro k m low high _ hm _ cap many
  obtain ⟨p,q,s,ok⟩ := found k low high
  simp only [valid, decide_eq_true_eq] at ok
  obtain ⟨cp,cq,bq,bp,pq,ps,ub,lower,upper,eq,gt⟩ := ok
  have hp := (testPrime p (by omega) (by omega)).mp cp
  have hq := (testPrime q (by omega) bq).mp cq
  have root : (p^2*q).sqrt = s := by
    have lo := Nat.le_sqrt'.mpr lower
    have hi := Nat.sqrt_lt'.mpr upper
    omega
  rw [count_exact _ (by omega) ub, count_exact (p-1) (by omega) (by omega)] at eq
  rw [count_exact (p-1) (by omega) (by omega)] at gt
  have rk : (p^2*q).sqrt.primeCounting - (p-1).primeCounting = k := by rw [root]; omega
  have witness := mixed_cube_class hp hq pq
  rw [rk] at witness
  refine ⟨p,p,q,hp,hp,hq,le_rfl,pq,?_,?_⟩
  · rw [← sq]
    by_contra! h
    have mono := Nat.monotone_primeCounting (Nat.sqrt_le_sqrt h)
    have smallM := small hm high cap many
    have rank := hm.2.2.2.1
    rw [rank_eq hm.2.2.1] at rank
    omega
  · rw [← sq]
    exact witness
