import OMAReductions.R_oeis_a288244_R1_H1_R1_H2_R1
import Mathlib

-- Initial prime count adapted from the sibling H1 proof by @ErwinTxp.
-- Source: https://oeis.org/A288244. The prime index is derived below,
-- using Legendre's counting identity rather than a table of prime ranks.
-- The short factorial gcd test is adapted from the proof by @ErwinTxp in PR #388236.

open Finset OMA.S_oeis_a288244

namespace IndexedGaps

private theorem test_iff {p r : ℕ} (hp : 1 < p) (hr : r < p)
    (hle : p ≤ r ^ 2) : (Nat.gcd p r.factorial == 1) = true ↔ p.Prime := by
  rw [beq_iff_eq]
  change p.Coprime r.factorial ↔ p.Prime
  rw [Nat.coprime_factorial_iff hp.ne']
  constructor
  · intro h
    by_contra hn
    exact (not_lt.mpr ((Nat.minFac_sq_le_self (by omega) hn).trans hle))
      (Nat.pow_lt_pow_left h (by decide : (2 : ℕ) ≠ 0))
  · intro h
    rwa [h.minFac_eq]

/-- Positive integers at most x left after sieving by the primes in ps. -/
private def survivors (ps : List ℕ) (x : ℕ) : Finset ℕ :=
  (Icc 1 x).filter fun r => ∀ p ∈ ps, ¬ p ∣ r

private theorem mem_surv {ps : List ℕ} {x y : ℕ} :
    y ∈ survivors ps x ↔ 1 ≤ y ∧ y ≤ x ∧ ∀ p ∈ ps, ¬ p ∣ y := by
  simp only [survivors, mem_filter, mem_Icc, and_assoc]

/-- Multiplication by p bijects the shorter sifted interval with
the multiples removed at this step. -/
private theorem legendre (x p : ℕ) (ps : List ℕ) (hp : p.Prime)
    (hs : ∀ q ∈ ps, q.Prime ∧ q < p) :
    (survivors (p :: ps) x).card =
      (survivors ps x).card - (survivors ps (x / p)).card := by
  have hrem : (survivors ps x).filter (fun v => p ∣ v) =
      (survivors ps (x / p)).image (fun v => v * p) := by
    ext v
    rw [mem_filter, mem_surv, mem_image]
    constructor
    · rintro ⟨⟨hv, hx, ha⟩, w, rfl⟩
      rw [mul_comm p w] at *
      refine ⟨w, mem_surv.mpr ⟨?_, (Nat.le_div_iff_mul_le hp.pos).mpr hx, ?_⟩, rfl⟩
      · exact Nat.pos_of_ne_zero (fun h => by simp [h] at hv)
      · exact fun q hq hd => ha q hq (dvd_mul_of_dvd_left hd p)
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨hw, hu, ht⟩ := mem_surv.mp hw
      refine ⟨⟨Nat.mul_pos hw hp.pos, (Nat.le_div_iff_mul_le hp.pos).mp hu, ?_⟩,
        dvd_mul_left _ _⟩
      intro q hq hd
      obtain ⟨hprime, hlt⟩ := hs q hq
      rcases hprime.dvd_mul.mp hd with h | h
      · exact ht q hq h
      · exact ((Nat.dvd_prime hp).mp h).elim hprime.ne_one hlt.ne
  have hkeep : (survivors ps x).filter (fun v => ¬ p ∣ v) = survivors (p :: ps) x := by
    ext v
    simp only [mem_filter, mem_surv, List.forall_mem_cons]
    tauto
  have count := card_filter_add_card_filter_not (s := survivors ps x) (fun v => p ∣ v)
  rw [hrem, hkeep, card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right hp.pos h)]
    at count
  omega

private theorem short {ps : List ℕ} {r x : ℕ}
    (complete : ∀ q, q ∈ ps ↔ q.Prime ∧ q ≤ r) (hx : x ≤ r) :
    (survivors ps x).card = min x 1 := by
  have e : survivors ps x = Icc 1 (min x 1) := by
    ext y
    rw [mem_surv, mem_Icc, le_min_iff]
    constructor
    · rintro ⟨hy, hxy, h⟩
      refine ⟨hy, hxy, ?_⟩
      by_contra! ht
      exact h y.minFac ((complete _).mpr
        ⟨Nat.minFac_prime ht.ne', (Nat.minFac_le hy).trans (hxy.trans hx)⟩)
        (Nat.minFac_dvd y)
    · rintro ⟨hy, hxy, hu⟩
      obtain rfl : y = 1 := le_antisymm hu hy
      exact ⟨le_rfl, hxy, fun q hq hd =>
        ((complete q).mp hq).1.ne_one (Nat.dvd_one.mp hd)⟩
  rw [e, Nat.card_Icc]
  omega

private def small (p : ℕ) : Bool :=
  if p ≤ 47 then decide p.Prime else Nat.gcd p (Nat.factorial 47) == 1

private def primes : List ℕ := [
    2153, 2143, 2141, 2137, 2131, 2129, 2113, 2111, 2099, 2089, 2087, 2083, 2081, 2069, 2063, 2053, 2039, 2029, 2027, 2017, 2011, 2003, 1999, 1997, 1993,
    1987, 1979, 1973, 1951, 1949, 1933, 1931, 1913, 1907, 1901, 1889, 1879, 1877, 1873, 1871, 1867, 1861, 1847, 1831, 1823, 1811, 1801, 1789, 1787, 1783,
    1777, 1759, 1753, 1747, 1741, 1733, 1723, 1721, 1709, 1699, 1697, 1693, 1669, 1667, 1663, 1657, 1637, 1627, 1621, 1619, 1613, 1609, 1607, 1601, 1597,
    1583, 1579, 1571, 1567, 1559, 1553, 1549, 1543, 1531, 1523, 1511, 1499, 1493, 1489, 1487, 1483, 1481, 1471, 1459, 1453, 1451, 1447, 1439, 1433, 1429,
    1427, 1423, 1409, 1399, 1381, 1373, 1367, 1361, 1327, 1321, 1319, 1307, 1303, 1301, 1297, 1291, 1289, 1283, 1279, 1277, 1259, 1249, 1237, 1231, 1229,
    1223, 1217, 1213, 1201, 1193, 1187, 1181, 1171, 1163, 1153, 1151, 1129, 1123, 1117, 1109, 1103, 1097, 1093, 1091, 1087, 1069, 1063, 1061, 1051, 1049,
    1039, 1033, 1031, 1021, 1019, 1013, 1009, 997, 991, 983, 977, 971, 967, 953, 947, 941, 937, 929, 919, 911, 907, 887, 883, 881, 877,
    863, 859, 857, 853, 839, 829, 827, 823, 821, 811, 809, 797, 787, 773, 769, 761, 757, 751, 743, 739, 733, 727, 719, 709, 701,
    691, 683, 677, 673, 661, 659, 653, 647, 643, 641, 631, 619, 617, 613, 607, 601, 599, 593, 587, 577, 571, 569, 563, 557, 547,
    541, 523, 521, 509, 503, 499, 491, 487, 479, 467, 463, 461, 457, 449, 443, 439, 433, 431, 421, 419, 409, 401, 397, 389, 383,
    379, 373, 367, 359, 353, 349, 347, 337, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263, 257, 251, 241, 239, 233,
    229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101,
    97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7, 5, 3, 2]

private def phi : List ℕ → ℕ → ℕ
  | [], x => x
  | p :: ps, x => if x ≤ p then min x 1 else phi ps x - phi ps (x / p)

private def removed : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | _+1, [] => 0
  | j+1, p :: ps => phi ps (4652316 / p) + removed j ps
private theorem phi_eq (ps : List ℕ) (x r : ℕ)
    (ord : ps.Pairwise (· > ·))
    (complete : ∀ q, q ∈ ps ↔ q.Prime ∧ q ≤ r) :
    phi ps x = (survivors ps x).card := by
  induction ps generalizing r x with
  | nil =>
    simp [phi, survivors, Nat.card_Icc]
  | cons p ps ih =>
    obtain ⟨hp, hpr⟩ := (complete p).mp (List.mem_cons_self ..)
    obtain ⟨ha, ho⟩ := List.pairwise_cons.mp ord
    have hs (q : ℕ) (hq : q ∈ ps) : q.Prime ∧ q < p :=
      ⟨((complete q).mp (List.mem_cons_of_mem p hq)).1, ha q hq⟩
    have ht (q : ℕ) : q ∈ ps ↔ q.Prime ∧ q ≤ p-1 := by
      constructor
      · intro h
        have e := hs q h
        exact ⟨e.1, by omega⟩
      · rintro ⟨h, hle⟩
        have hpos := hp.pos
        exact (List.mem_cons.mp ((complete q).mpr ⟨h, by omega⟩)).resolve_left (by omega)
    rw [phi]
    split
    · exact (short complete (by omega)).symm
    · rw [ih _ _ ho ht, ih _ _ ho ht, legendre x p ps hp hs]

private theorem peel (ps : List ℕ) (m : ℕ) (h : ∀ p ∈ ps, p < 4652316) :
    phi ps 4652316 = phi (ps.drop m) 4652316 - removed m ps := by
  induction m generalizing ps with
  | zero => simp [removed]
  | succ m ih =>
    cases ps with
    | nil => simp [removed]
    | cons p ps =>
      have hp := h p (List.mem_cons_self ..)
      rw [phi, if_neg (not_le.mpr hp), List.drop_succ_cons, removed,
        ih ps (fun q hq => h q (List.mem_cons_of_mem p hq))]
      omega

set_option maxRecDepth 6000 in
private theorem prime_list : primes = ((List.range 2161).filter small).reverse := by
  decide +kernel

private theorem complete (q : ℕ) : q ∈ primes ↔ q.Prime ∧ q ≤ 2160 := by
  rw [prime_list, List.mem_reverse, List.mem_filter, List.mem_range]
  by_cases h : q < 2161
  · have ht : small q = true ↔ q.Prime := by
      unfold small
      split
      · exact decide_eq_true_iff
      · exact test_iff (by omega) (by omega) (by omega)
    rw [ht]
    exact ⟨fun e => ⟨e.2, by omega⟩, fun e => ⟨h, e.1⟩⟩
  · exact ⟨fun e => (h e.1).elim, fun e => (h (by omega)).elim⟩

private theorem ordered : primes.Pairwise (· > ·) := by
  rw [prime_list, List.pairwise_reverse]
  exact List.pairwise_lt_range.filter _

private theorem step {i m a b : ℕ}
    (h : phi (primes.drop (i + m)) 4652316 = a)
    (v : removed m (primes.drop i) = b) :
    phi (primes.drop i) 4652316 = a - b := by
  rw [peel _ m (fun p hp =>
    lt_of_le_of_lt ((complete p).mp (List.mem_of_mem_drop hp)).2 (by decide)),
    List.drop_drop, h, v]

-- Work in disjoint groups of sieving primes to limit peak memory.
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem base : phi primes 4652316 = 325526 := by
  have b325 : phi (primes.drop 325) 4652316 = 4652316 := by
    rw [show primes.drop 325 = [] by decide +kernel, phi]
  have b309 : phi (primes.drop 309) 4652316 = 632995 :=
    step (i := 309) (a := 4652316) (m := 16) (b := 4019321) b325 (by decide +kernel)
  have b302 : phi (primes.drop 302) 4652316 = 572410 :=
    step (i := 302) (a := 632995) (m := 7) (b := 60585) b309 (by decide +kernel)
  have b296 : phi (primes.drop 296) 4652316 = 540089 :=
    step (i := 296) (a := 572410) (m := 6) (b := 32321) b302 (by decide +kernel)
  have b291 : phi (primes.drop 291) 4652316 = 520205 :=
    step (i := 291) (a := 540089) (m := 5) (b := 19884) b296 (by decide +kernel)
  have b286 : phi (primes.drop 286) 4652316 = 504244 :=
    step (i := 286) (a := 520205) (m := 5) (b := 15961) b291 (by decide +kernel)
  have b280 : phi (primes.drop 280) 4652316 = 487836 :=
    step (i := 280) (a := 504244) (m := 6) (b := 16408) b286 (by decide +kernel)
  have b274 : phi (primes.drop 274) 4652316 = 473830 :=
    step (i := 274) (a := 487836) (m := 6) (b := 14006) b280 (by decide +kernel)
  have b267 : phi (primes.drop 267) 4652316 = 459613 :=
    step (i := 267) (a := 473830) (m := 7) (b := 14217) b274 (by decide +kernel)
  have b259 : phi (primes.drop 259) 4652316 = 445508 :=
    step (i := 259) (a := 459613) (m := 8) (b := 14105) b267 (by decide +kernel)
  have b249 : phi (primes.drop 249) 4652316 = 430711 :=
    step (i := 249) (a := 445508) (m := 10) (b := 14797) b259 (by decide +kernel)
  have b238 : phi (primes.drop 238) 4652316 = 416827 :=
    step (i := 238) (a := 430711) (m := 11) (b := 13884) b249 (by decide +kernel)
  have b225 : phi (primes.drop 225) 4652316 = 402799 :=
    step (i := 225) (a := 416827) (m := 13) (b := 14028) b238 (by decide +kernel)
  have b210 : phi (primes.drop 210) 4652316 = 389450 :=
    step (i := 210) (a := 402799) (m := 15) (b := 13349) b225 (by decide +kernel)
  have b194 : phi (primes.drop 194) 4652316 = 377365 :=
    step (i := 194) (a := 389450) (m := 16) (b := 12085) b210 (by decide +kernel)
  have b176 : phi (primes.drop 176) 4652316 = 366168 :=
    step (i := 176) (a := 377365) (m := 18) (b := 11197) b194 (by decide +kernel)
  have b156 : phi (primes.drop 156) 4652316 = 356005 :=
    step (i := 156) (a := 366168) (m := 20) (b := 10163) b176 (by decide +kernel)
  have b135 : phi (primes.drop 135) 4652316 = 347315 :=
    step (i := 135) (a := 356005) (m := 21) (b := 8690) b156 (by decide +kernel)
  have b113 : phi (primes.drop 113) 4652316 = 340150 :=
    step (i := 113) (a := 347315) (m := 22) (b := 7165) b135 (by decide +kernel)
  have b90 : phi (primes.drop 90) 4652316 = 334503 :=
    step (i := 90) (a := 340150) (m := 23) (b := 5647) b113 (by decide +kernel)
  have b67 : phi (primes.drop 67) 4652316 = 330290 :=
    step (i := 67) (a := 334503) (m := 23) (b := 4213) b90 (by decide +kernel)
  have b45 : phi (primes.drop 45) 4652316 = 327563 :=
    step (i := 45) (a := 330290) (m := 22) (b := 2727) b67 (by decide +kernel)
  have b22 : phi (primes.drop 22) 4652316 = 325971 :=
    step (i := 22) (a := 327563) (m := 23) (b := 1592) b45 (by decide +kernel)
  have b0 : phi (primes.drop 0) 4652316 = 325526 :=
    step (i := 0) (a := 325971) (m := 22) (b := 445) b22 (by decide +kernel)
  exact b0

/-- The integers remaining when r reaches the square root are 1
and the primes greater than r. -/
private theorem count_from_sieve (ps : List ℕ) (r x : ℕ)
    (hpr : ∀ q, q ∈ ps ↔ q.Prime ∧ q ≤ r)
    (ord : ps.Pairwise (· > ·)) (hr : 1 ≤ r) (hx : r ≤ x) (hx' : x ≤ r^2) :
    Nat.count Nat.Prime (x+1) + 1 = phi ps x + ps.length := by
  have sub : ps.toFinset ⊆ x.primesLE := by
    intro p hp
    obtain ⟨hp, he⟩ := (hpr p).mp (List.mem_toFinset.mp hp)
    exact Nat.mem_primesLE.mpr ⟨he.trans hx, hp⟩
  have eq : survivors ps x = insert 1 (x.primesLE \ ps.toFinset) := by
    ext y
    rw [mem_surv, mem_insert, mem_sdiff, Nat.mem_primesLE, List.mem_toFinset]
    constructor
    · rintro ⟨h1, hy, h⟩
      by_cases he : y = 1
      · exact Or.inl he
      have hprime : y.Prime := by
        by_contra hn
        have hsm : y.minFac ≤ r := by
          by_contra! ht
          exact (not_lt.mpr ((Nat.minFac_sq_le_self (by omega) hn).trans
            (hy.trans hx'))) (Nat.pow_lt_pow_left ht (by decide : (2 : ℕ) ≠ 0))
        exact h _ ((hpr _).mpr ⟨Nat.minFac_prime he, hsm⟩) (Nat.minFac_dvd y)
      exact Or.inr ⟨⟨hy, hprime⟩, fun hm => h y hm dvd_rfl⟩
    · rintro (rfl | ⟨⟨hy, hp⟩, hm⟩)
      · exact ⟨le_rfl, hr.trans hx, fun p h hd =>
          ((hpr p).mp h).1.ne_one (Nat.dvd_one.mp hd)⟩
      · refine ⟨hp.pos, hy, ?_⟩
        intro q hq hd
        rcases (Nat.dvd_prime hp).mp hd with h | h
        · exact ((hpr q).mp hq).1.ne_one h
        · exact hm (h ▸ hq)
  have hn : 1 ∉ x.primesLE \ ps.toFinset := by
    exact fun h => Nat.not_prime_one (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2
  have hl := card_le_card sub
  rw [Nat.count_eq_card_filter_range, ← Nat.primesLE_eq_filter_range, phi_eq ps x r ord hpr,
    eq, card_insert_of_notMem hn, card_sdiff_of_subset sub,
    ← List.toFinset_card_of_nodup ord.nodup]
  omega

private theorem count_from_data {ps : List ℕ} {r x : ℕ}
    (hpr : ∀ q, q ∈ ps ↔ q.Prime ∧ q ≤ r) (ord : ps.Pairwise (· > ·))
    (hr : 1 ≤ r) (hx : r ≤ x) (hx' : x ≤ r^2)
    (hs : phi ps x = 325526) (hl : ps.length = 325) :
    Nat.count Nat.Prime (x+1) = 325850 := by
  have e := count_from_sieve ps r x hpr ord hr hx hx'
  omega

set_option maxRecDepth 5000 in
private theorem rank : Nat.count Nat.Prime (4652316+1) = 325850 :=
  count_from_data (ps := primes) (r := 2160) (x := 4652316) complete ordered
    (by decide) (by decide) (by decide) base (by decide +kernel)
end IndexedGaps


/- Sieve blocks of odd numbers, keeping 256 previous odd positions for overlap.
At a prime in the block, use three nearby primes to bound all three differences.
For the few sparse windows provide earlier primes explicitly, or compute the
prime index to prove membership in the excluded set. The first block starts at
rank 325850, so that index is included among the internal exclusions. -/

namespace BJ
def reps (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => let v := reps p d; v ||| (v <<< (p * 2^d))
def small (p : ℕ) := p ≤ 100 || Nat.gcd p (Nat.factorial 100) == 1
def mark (a i : ℕ) :=
  let p := 2*i+3
  if p ≤ 10000 && small p && p*p ≤ 2*(a+524288)+1 then
    let r := (i+1+p-a%p)%p
    reps p (19 - Nat.log2 p) <<< r
  else 0
def sieve (a : ℕ) : ℕ → ℕ → ℕ
  | 0, i => mark a i
  | d+1, i => sieve a d i ||| sieve a d (i + 2^d)
def run (a : ℕ) := sieve a 13 0

def x (a : ℕ) := 2*a+1
def base (a : ℕ) := Nat.count Nat.Prime (x a)
def pm (a : ℕ) := (run a) ^^^ ((1 <<< 524288)-1)
lemma bits (p d j : ℕ) (hp : 0 < p) (hj : j < p*2^d) :
    (reps p d).testBit j = true ↔ p ∣ j := by
  induction d generalizing j with
  | zero =>
    simp only [pow_zero,mul_one] at hj
    rw [reps, show 1 = (2:ℕ)^0 by rfl, Nat.testBit_two_pow, decide_eq_true_eq,
        Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt hj, eq_comm]
  | succ d ih =>
    rw [pow_succ, ← mul_assoc] at hj
    rw [reps,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq]
    have hb : reps p d < 2^(p*2^d) := by
      clear ih hj
      induction d with
      | zero => simpa [reps] using Nat.one_lt_two_pow hp.ne'
      | succ d h =>
        rw [reps, pow_succ, ← mul_assoc, mul_two]
        apply Nat.or_lt_two_pow
        · exact h.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
        · rw [Nat.shiftLeft_eq,pow_add]
          exact Nat.mul_lt_mul_of_pos_right h (by positivity)
    by_cases h : j < p*2^d
    · simp [ih j h, not_le.mpr h]
    · have ge := not_lt.mp h
      rw [Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by omega) ge)),
          ih _ (by omega), Nat.dvd_sub_iff_left ge (dvd_mul_right _ _)]
      simp [ge]

lemma point (i a j : ℕ) (hj : j < 524288) :
    (mark a i).testBit j = true ↔
    ((2*i+3 ≤ 10000 ∧ small (2*i+3) = true) ∧ (2*i+3)*(2*i+3) ≤ 2*(a+524288)+1) ∧ 2*i+3 ∣ x (a+j) := by
  let p := 2*i+3
  let t := i+1+p-a%p
  let r := t%p
  have pp : 0 < p := by unfold p; omega
  have hr : r < p := Nat.mod_lt _ pp
  have hd : p ∣ x (a+r) := by
    have ht : p ∣ x (a+t) := by
      have ha := Nat.mod_lt a pp
      have hm := Nat.mod_le a p
      have hx : x (a+t) = 2*(a-a%p)+3*p := by unfold x t; have ep : p = 2*i+3 := rfl; omega
      rw [hx]
      exact dvd_add (dvd_mul_of_dvd_right (Nat.dvd_sub_mod a) _) (dvd_mul_left _ _)
    have hh : x (a+r) ≡ x (a+t) [MOD p] :=
      ((Nat.ModEq.refl 2).mul ((Nat.ModEq.refl a).add (Nat.mod_mod t p))).add_right 1
    exact Nat.dvd_of_mod_eq_zero (Eq.trans hh (Nat.mod_eq_zero_of_dvd ht))
  have cop : p.Coprime 2 := Nat.coprime_two_right.mpr ⟨i+1,by unfold p; omega⟩
  change (if decide (p ≤ 10000) && small p && decide (p*p ≤ 2*(a+524288)+1) then reps p (19-p.log2) <<< r else 0 : ℕ).testBit j = true ↔ ((p ≤ 10000 ∧ small p = true) ∧ p*p ≤ 2*(a+524288)+1) ∧ p ∣ x (a+j)
  split
  next ok =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    have hn : 524288 ≤ p*2^(19-p.log2) := by
      calc
        _ = 2^19 := by rfl
        _ ≤ 2^(p.log2+(19-p.log2)) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.log2_self_le pp.ne')
    rw [and_iff_right ok,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
        bits _ _ _ pp (by omega)]
    constructor
    · rintro ⟨h,h'⟩
      rw [show x (a+j) = x (a+r) + 2*(j-r) by unfold x; omega]
      exact dvd_add hd (dvd_mul_of_dvd_right h' _)
    · intro h
      have ge : r ≤ j := by
        by_contra! he
        have sub := Nat.dvd_sub hd h
        rw [show x (a+r)-x (a+j) = 2*(r-j) by unfold x; omega] at sub
        have := Nat.le_of_dvd (by omega : 0 < r-j) (cop.dvd_of_dvd_mul_left sub)
        omega
      have sub := Nat.dvd_sub h hd
      rw [show x (a+j)-x (a+r) = 2*(j-r) by unfold x; omega] at sub
      exact ⟨ge,cop.dvd_of_dvd_mul_left sub⟩
  next bad =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at bad
    simp [bad]

lemma sweep (a d i j : ℕ) :
    (sieve a d i).testBit j = true ↔ ∃ k, i ≤ k ∧ k < i+2^d ∧ (mark a k).testBit j = true := by
  induction d generalizing i with
  | zero =>
    rw [sieve]
    constructor
    · exact fun h => ⟨i,le_rfl,by simp,h⟩
    · rintro ⟨k,h1,h2,h⟩
      have : k = i := by simp only [pow_zero] at h2; omega
      exact this ▸ h
  | succ d ih =>
    rw [sieve,Nat.testBit_or,Bool.or_eq_true,ih,ih,pow_succ]
    constructor
    · rintro (⟨k,hl,hr,h⟩|⟨k,hl,hr,h⟩) <;> exact ⟨k,by omega,by omega,h⟩
    · rintro ⟨k,hl,hr,h⟩
      by_cases e : k < i+2^d
      · exact Or.inl ⟨k,hl,e,h⟩
      · exact Or.inr ⟨k,by omega,by omega,h⟩

lemma pm_spec (a j : ℕ) (ha : 5001 ≤ a) (hj : j < 524288) (hx : x (a+j) < 100000000) :
    (pm a).testBit j = true ↔ (x (a+j)).Prime := by
  have aux (k : ℕ) : ((1 <<< k)-1 : ℕ).testBit j = decide (j < k) := by
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
  rw [pm,run,Nat.testBit_xor,aux,decide_eq_true hj,Bool.xor_true,Bool.not_eq_true',← Bool.not_eq_true,sweep]
  have gt : 10000 < x (a+j) := by unfold x; omega
  constructor
  · intro h
    by_contra hc
    let p := (x (a+j)).minFac
    have prime : p.Prime := Nat.minFac_prime (by omega)
    have ub : p ≤ 10000 := by
      have hb : p^2 ≤ x (a+j) := Nat.minFac_sq_le_self (by omega) hc
      nlinarith
    have dv : p ∣ x (a+j) := Nat.minFac_dvd _
    have odd : p%2 = 1 := prime.eq_two_or_odd.resolve_left (by
      intro he
      rw [he] at dv
      unfold x at dv
      omega)
    have pl := prime.two_le
    have smallp : small p = true := by
      simp only [small,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
      by_cases e : p ≤ 100
      · exact Or.inl e
      · exact Or.inr ((Nat.coprime_factorial_iff prime.ne_one).mpr (by rw [prime.minFac_eq]; omega)).gcd_eq_one
    apply h
    refine ⟨(p-3)/2,by omega,by norm_num; omega,(point _ _ _ hj).mpr ?_⟩
    rw [show 2*((p-3)/2)+3=p by omega]
    have hb : p^2 ≤ x (a+j) := Nat.minFac_sq_le_self (by omega) hc
    rw [pow_two] at hb
    exact ⟨⟨⟨ub,smallp⟩,hb.trans (by unfold x; omega)⟩,dv⟩
  · rintro prime ⟨i,_,_,h⟩
    obtain ⟨⟨⟨le,_⟩,_⟩,dv⟩ := (point i a j hj).mp h
    rcases (Nat.dvd_prime prime).mp dv with e|e <;> omega
open Finset
-- Adapted from worker i on OeisA262403.conjecture_4.R2.H1.
def quickRep (p m : ℕ) : ℕ := ((1 <<< (p*m))-1) / ((1 <<< p)-1)
def lanes (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => lanes n r + ((n >>> r) &&& quickRep 16 32768) % 65535

def num (n : ℕ) := lanes n 16
def rp (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => 2^p * rp p m + 1

theorem qr (p m : ℕ) (hp : 0 < p) : quickRep p m = rp p m := by
  have hh : 1 < 2^p := Nat.one_lt_two_pow hp.ne'
  have h : (2^p-1)*rp p m + 1 = 2^(p*m) := by
    induction m with
    | zero => simp [rp]
    | succ m ih =>
      rw [rp, Nat.mul_succ p m, pow_add, ← ih]
      nlinarith [Nat.sub_add_cancel (le_of_lt hh)]
  simp only [quickRep, Nat.shiftLeft_eq, one_mul, ← h, Nat.add_sub_cancel]
  exact Nat.mul_div_cancel_left _ (by omega)

def bit (n i : ℕ) := if n.testBit i then 1 else 0

theorem laneStep (n m : ℕ) :
    n &&& rp 16 (m+1) = 2^16 * ((n >>> 16) &&& rp 16 m) + bit n 0 := by
  have b : bit n 0 < 2^16 := by unfold bit; split <;> decide
  apply Nat.eq_of_testBit_eq
  intro i
  rw [rp, Nat.testBit_and, Nat.testBit_two_pow_mul_add _ (by decide : 1 < 2^16),
    Nat.testBit_two_pow_mul_add _ b]
  by_cases h : i < 16
  · rw [if_pos h, if_pos h]
    by_cases hi : i = 0
    · subst i
      unfold bit
      cases n.testBit 0 <;> rfl
    · have ei : 1 < 2^i := Nat.one_lt_two_pow hi
      have bi : bit n 0 < 2^i := by unfold bit; split <;> omega
      rw [Nat.testBit_lt_two_pow ei, Nat.testBit_lt_two_pow bi, Bool.and_false]
  · rw [if_neg h, if_neg h, Nat.testBit_and, Nat.testBit_shiftRight,
      show 16 + (i-16) = i by omega]

theorem laneCount (n m : ℕ) (hm : m ≤ 32768) :
    (n &&& rp 16 m) % 65535 = ∑ j ∈ range m, bit n (16*j) := by
  induction m generalizing n with
  | zero => simp [rp]
  | succ m ih =>
    have h := ih (n >>> 16) (by omega)
    have lt : (∑ j ∈ range m, bit (n >>> 16) (16*j)) + bit n 0 < 65535 := by
      have u : (∑ j ∈ range m, bit (n >>> 16) (16*j)) ≤ ∑ _j ∈ range m, (1:ℕ) := by
        apply sum_le_sum
        intro i _
        unfold bit
        split <;> decide
      simp only [sum_const, card_range, smul_eq_mul, mul_one] at u
      unfold bit at *
      split <;> omega
    rw [laneStep, Nat.add_mod, Nat.mul_mod, show (2:ℕ)^16 % 65535 = 1 by decide, one_mul,
      Nat.mod_mod, h, Nat.mod_eq_of_lt (show bit n 0 < 65535 by unfold bit; split <;> decide),
      Nat.mod_eq_of_lt lt, Finset.sum_range_succ']
    simp only [bit, Nat.testBit_shiftRight, Nat.mul_succ, mul_zero, add_comm 16]

theorem laneRows (n r : ℕ) :
    lanes n r = ∑ j ∈ range 32768, ∑ i ∈ range r, bit n (16*j+i) := by
  induction r with
  | zero => simp [lanes]
  | succ r ih =>
    rw [lanes, qr _ _ (by decide), laneCount _ _ le_rfl, ih]
    simp only [sum_range_succ (n := r), sum_add_distrib]
    simp only [bit, Nat.testBit_shiftRight, add_comm r]

theorem flatten (n t : ℕ) : (∑ j ∈ range t, ∑ i ∈ range 16, bit n (16*j+i)) =
    ∑ i ∈ range (16*t), bit n i := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add]

theorem pop (n k : ℕ) (hk : k ≤ 524288) :
    num (n % 2^k) = ∑ i ∈ range k, bit n i := by
  rw [num, laneRows, flatten, show 16*32768 = k + (524288-k) by omega, sum_range_add]
  have z : (∑ x ∈ range (524288-k), bit (n % 2^k) (k+x)) = 0 := by
    apply sum_eq_zero
    intro x _
    simp [bit, Nat.testBit_mod_two_pow]
  rw [z, add_zero]
  apply sum_congr rfl
  intro x hx
  simp [bit, Nat.testBit_mod_two_pow, mem_range.mp hx]
def cnt (m l : ℕ) := num (m % (1 <<< l))

lemma step_base (a : ℕ) (ha : 5001 ≤ a) :
    base (a+1) = base a + if (x a).Prime then 1 else 0 := by
  have hn : ¬(x a + 1).Prime := fun h => by
    rcases h.eq_two_or_odd with h|h <;> unfold x at h <;> omega
  unfold base
  rw [show x (a+1) = x a + 1 + 1 by unfold x; omega,Nat.count_succ,if_neg hn,add_zero,
      Nat.count_succ]

lemma counting (a l : ℕ) (ha : 5001 ≤ a) (hl : l ≤ 524288) (hx : x (a+l) ≤ 100000001) :
    base (a+l) = base a + cnt (pm a) l := by
  rw [cnt,Nat.shiftLeft_eq,one_mul,pop _ _ hl]
  induction l with
  | zero => simp
  | succ l ih =>
    have hu : x (a+l) < 100000000 := by unfold x at *; omega
    rw [← add_assoc,step_base _ (by omega), ih (by omega) (by omega),sum_range_succ]
    simp only [bit,pm_spec a l ha (by omega) hu,add_assoc]
abbrev Masks := ℕ × ℕ × ℕ
def glue (d : ℕ) (u v : Masks) : Masks :=
  let A := v.1 <<< d
  let B := v.2.1 <<< d
  let C := v.2.2 <<< d
  (u.1 ||| A, u.2.1 ||| B ||| (u.1 &&& A),
    u.2.2 ||| C ||| (u.2.1 &&& A) ||| (u.1 &&& B))

def many (d : ℕ) (m : Masks) : ℕ → Masks
  | 0 => (0,0,0)
  | k+1 => glue d m (many d m k)

def dense (M k : ℕ) := (many 8 (many 1 (M <<< 1,0,0) 8) k).2.2

def Sound (a l d : ℕ) (u : Masks) := ∀ i, d ≤ i → i < l →
  ((u.1.testBit i = true → base (a+(i-d))+1 ≤ base (a+i)) ∧
   (u.2.1.testBit i = true → base (a+(i-d))+2 ≤ base (a+i)) ∧
   (u.2.2.testBit i = true → base (a+(i-d))+3 ≤ base (a+i)))

lemma mono_base {a b : ℕ} (h : a ≤ b) : base a ≤ base b :=
  Nat.count_monotone _ (show x a ≤ x b by unfold x; omega)

lemma joined {a l d e : ℕ} {u v : Masks} (hu : Sound a l d u) (hv : Sound a l e v) :
    Sound a l (d+e) (glue d u v) := by
  intro i hi hl
  have h := hu i (by omega) hl
  have g := hv (i-d) (by omega) (by omega)
  rw [show i-d-e = i-(d+e) by omega] at g
  have h1 := mono_base (show a+(i-(d+e)) ≤ a+(i-d) by omega)
  have h2 := mono_base (show a+(i-d) ≤ a+i by omega)
  obtain ⟨hA,hB,hC⟩ := h
  obtain ⟨gA,gB,gC⟩ := g
  simp only [glue, Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨?_,?_,?_⟩
  · rintro (x|⟨_,x⟩)
    · have := hA x; omega
    · have := gA x; omega
  · rintro ((x|⟨_,x⟩)|⟨x,_,y⟩)
    · have := hB x; omega
    · have := gB x; omega
    · have := hA x; have := gA y; omega
  · rintro (((x|⟨_,x⟩)|⟨x,_,y⟩)|⟨x,_,y⟩)
    · have := hC x; omega
    · have := gC x; omega
    · have := hB x; have := gA y; omega
    · have := hA x; have := gB y; omega

lemma many_ok {a l d : ℕ} {u : Masks} (h : Sound a l d u) (k : ℕ) :
    Sound a l (d*k) (many d u k) := by
  induction k with
  | zero => simp [Sound,many]
  | succ k ih =>
    rw [many,mul_add,mul_one,add_comm]
    exact joined h ih

lemma dense_ok {a l : ℕ} (ha : 5001 ≤ a) (hl : l ≤ 524288) (hx : x (a+l) ≤ 100000001)
    (k i : ℕ) (hi : 8*k ≤ i) (hi' : i < l) (h : (dense (pm a) k).testBit i = true) :
    base (a+(i-8*k))+3 ≤ base (a+i) := by
  have hs : Sound a l 1 (pm a <<< 1,0,0) := by
    intro t ht ht'
    simp [Nat.testBit_shiftLeft,ht]
    intro hp
    have pr := (pm_spec a (t-1) ha (by omega)
      (by unfold x at *; omega)).mp hp
    rw [show a+t = a+(t-1)+1 by omega, step_base _ (by omega), if_pos pr]
    exact Nat.lt_succ_self _
  exact ((many_ok (many_ok hs 8) k i hi hi').2.2 h)
def excluded := ({325850,331503,436610,415067,597309,381993,1319943,474027,491235,566212,
    536651,515908} : Finset ℕ)

def ok (a c M i u v w : ℕ) : Bool :=
    (decide (u < v) && decide (v < w) && decide (w < i) &&
     M.testBit u && M.testBit v && M.testBit w &&
     decide (2*((2*(i-u))*(2*(i-v))*(2*(i-w))) ≤ x (a+i))) ||
    (decide (c ≠ 0) && decide (c + cnt M i - cnt M 256 - 2 ∈ excluded))

abbrev Cases := List (ℕ × ℕ × ℕ × ℕ)
def extra (a c M : ℕ) : Cases → ℕ
  | [] => 0
  | (i,u,v,w)::xs =>
    let rest := extra a c M xs
    if ok a c M i u v w then rest ||| (1 <<< i) else rest

def check (a l c e k : ℕ) (xs : Cases) : Bool :=
  let M := pm a
  let all := (dense M k ||| extra a c M xs) ||| run a
  (decide (e = 0) || (decide (c ≠ 0) && decide (c + cnt M l = e + cnt M 256))) &&
    ((all >>> 256) % (1 <<< (l-256)) == (1 <<< (l-256))-1)

lemma extra_ok {a c M i : ℕ} {xs : Cases} (hx : (extra a c M xs).testBit i = true) :
    ∃ u v w, ok a c M i u v w = true := by
  induction xs with
  | nil => simp [extra] at hx
  | cons y xs ih =>
    rcases y with ⟨j,u,v,w⟩
    simp only [extra] at hx
    split at hx
    next h =>
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,
        decide_eq_true_eq] at hx
      rcases hx with h'|rfl
      · exact ih h'
      · exact ⟨u,v,w,h⟩
    next => exact ih hx

lemma cover {a l c e k i : ℕ} {xs : Cases} (h : check a l c e k xs = true)
    (hi : 256 ≤ i) (hl : i < l) (hp : (pm a).testBit i = true) (hu : l ≤ 524288) :
    (dense (pm a) k).testBit i = true ∨ ∃ u v w, ok a c (pm a) i u v w = true := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at h
  have hh := congrArg (fun z : ℕ => z.testBit (i-256)) h.2
  have aux (n j : ℕ) : ((1 <<< n)-1 : ℕ).testBit j = decide (j < n) := by
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
  rw [pm,Nat.testBit_xor,aux,decide_eq_true (by omega : i < 524288)] at hp
  have hr : (run a).testBit i = false := by
    simpa using hp
  change (_ % (1 <<< (l-256)) : ℕ).testBit (i-256) = ((1 <<< (l-256))-1 : ℕ).testBit (i-256) at hh
  rw [aux,Nat.shiftLeft_eq,one_mul,Nat.testBit_mod_two_pow,
    decide_eq_true (by omega : i-256 < l-256), Bool.true_and,Nat.testBit_shiftRight,
    show 256+(i-256) = i by omega, Nat.testBit_or,hr,Bool.or_false,Nat.testBit_or,
    Bool.or_eq_true] at hh
  exact hh.imp_right extra_ok
noncomputable abbrev P (j : ℕ) := Nat.nth Nat.Prime j

def Goal (k : ℕ) : Prop :=
  2 * ((P (k+2) - P (k-1)) * (P (k+2) - P k) * (P (k+2) - P (k+1))) ≤ P (k+2)

lemma via (k a i u v w : ℕ) (heq : P (k+2) = x (a+i))
    (hu : base (a+u)+3 ≤ base (a+i))
    (hv : base (a+v)+2 ≤ base (a+i))
    (hw : base (a+w)+1 ≤ base (a+i))
    (hb : 2*((2*(i-u))*(2*(i-v))*(2*(i-w))) ≤ x (a+i)) : Goal k := by
  have hcount : base (a+i) = k+2 := by
    unfold base
    rw [← heq]
    exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _
  have aux (j r : ℕ) (h : base (a+j) ≤ r) : x (a+i) - P r ≤ 2*(i-j) := by
    have b : x (a+j) ≤ P r := (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp h
    unfold x at *
    omega
  unfold Goal
  rw [heq]
  exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.mul_le_mul (aux u _ (by omega)) (aux v _ (by omega))) (aux w _ (by omega)))) hb

lemma at_bit {a l : ℕ} (ha : 5001 ≤ a) (hl : l ≤ 524288) (hx : x (a+l) ≤ 100000001)
    (u v : ℕ) (hu : u < v) (hv : v < l) (bitu : (pm a).testBit u = true) :
    base (a+u)+1 ≤ base (a+v) := by
  have prime := (pm_spec a u ha (by omega) (by unfold x at *; omega)).mp bitu
  have h := mono_base (show a+u+1 ≤ a+v by omega)
  rw [step_base _ (by omega),if_pos prime] at h
  exact h

def Done (s t c e : ℕ) : Prop :=
  (c = 0 ∨ base s = c) →
  (e = 0 ∨ base t = e) ∧
  ∀ k, k ∉ excluded → x s ≤ P (k+2) → P (k+2) < x t → Goal k

lemma merge {s t u c e f : ℕ} (h : Done s t c e) (g : Done t u e f) : Done s u c f := by
  intro hs
  obtain ⟨ht,h1⟩ := h hs
  obtain ⟨hu,h2⟩ := g ht
  refine ⟨hu,fun k hk lo hi => ?_⟩
  rcases lt_or_ge (P (k+2)) (x t) with hl|hl
  · exact h1 k hk lo hl
  · exact h2 k hk hl hi

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
lemma segment (a l c e k : ℕ) (xs : Cases) (ha : 5001 ≤ a) (hl : l ≤ 524288)
    (hx : x (a+l) ≤ 100000001) (hlo : 256 ≤ l) (hk : 8*k ≤ 256)
    (hcube : 2*((2*(8*k))*(2*(8*k))*(2*(8*k))) ≤ x (a+256))
    (h : check a l c e k xs = true) : Done (a+256) (a+l) c e := by
  intro hstart
  have hd := counting a 256 ha (by decide) (le_trans (show x (a+256) ≤ x (a+l) by unfold x; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left hlo a)) _) hx)
  constructor
  · have hu := counting a l ha hl hx
    simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h.1 with hz|⟨hn,hc⟩
    · exact Or.inl hz
    · exact Or.inr (by omega)
  intro n hn lo hi
  have prime : (P (n+2)).Prime := Nat.prime_nth_prime _
  have odd := prime.eq_two_or_odd.resolve_left (by unfold x at lo; omega)
  let i := P (n+2)/2-a
  have hi1 : 256 ≤ i := by unfold i; unfold x at lo; omega
  have hi2 : i < l := by unfold i; unfold x at hi; omega
  have heq : P (n+2) = x (a+i) := by unfold i x; unfold x at lo; omega
  have pi' := (pm_spec a i ha (by omega) (by unfold x at *; omega)).mpr (heq ▸ prime)
  rcases cover h hi1 hi2 pi' hl with hit|⟨u,v,w,cert⟩
  · have h3 := dense_ok ha hl hx k i (by omega) hi2 hit
    apply via n a i (i-8*k) (i-8*k) (i-8*k) heq h3 (by omega) (by omega)
    rw [show i-(i-8*k)=8*k by omega]
    exact hcube.trans (by unfold x; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left hi1 a)) _)
  · simp only [ok,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at cert
    rcases cert with ⟨⟨⟨⟨⟨⟨hu,hv⟩,hw⟩,bu⟩,bv⟩,bw⟩,hb⟩|⟨hnz,ex⟩
    · have h1 := at_bit ha hl hx u v hu (by omega) bu
      have h2 := at_bit ha hl hx v w hv (by omega) bv
      have h3 := at_bit ha hl hx w i hw hi2 bw
      exact via n a i u v w heq (by omega) (by omega) h3 hb
    · have hi' := counting a i ha (by omega) (by unfold x at *; omega)
      have hc : base (a+i) = n+2 := by
        unfold base
        rw [← heq]
        exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _
      rw [show c + cnt (pm a) i - cnt (pm a) 256 - 2 = n by omega] at ex
      exact (hn ex).elim
private def sparse0 : Cases := [(351,252,256,274),(354,256,274,351),(358,274,351,354),(3819,3753,3759,3781),(5508,5434,5442,5484),(5529,5442,5484,5508),(6957,6874,6924,6934),(13336,13269,13288,13296),(19228,19158,19159,19207),(19249,19159,19207,19228),(19947,19882,19909,19911),(23556,23487,23526,23544),(30564,30496,30508,30529),(32029,31962,31983,31998),(39421,39339,39364,39399),(43486,43401,43402,43423),(43488,43402,43423,43486),(43494,43423,43486,43488),(45828,45762,45766,45789),(45832,45766,45789,45828),(52264,52189,52224,52251),(54387,54322,54331,54369),(54396,54331,54369,54387),(55458,55387,55404,55429),(62814,62736,62773,62779),(67836,67771,67783,67818),(69544,69478,69511,69526),(70779,70714,70716,70756),(70804,70716,70756,70779),(79422,79356,79387,79389),(89071,89002,89019,89053),(101833,101761,101779,101793),(103069,102997,103012,103044),(112401,112324,112353,112354),(114454,114384,114394,114417),(114459,114394,114417,114454),(124561,124494,124497,124536),(124564,124497,124536,124561),(127029,126963,126997,127012),(129783,129718,129723,129753),(132111,132043,132078,132091),(132777,132706,132736,132762),(132978,132913,132927,132958),(138132,138063,138064,138112),(138133,138064,138112,138132),(139818,139747,139761,139792),(139828,139761,139792,139818),(149241,149176,149197,149227),(153192,153106,153108,153163),(153202,153108,153163,153192),(160867,160794,160803,160839),(160876,160803,160839,160867),(172029,171957,171987,172011),(172518,172452,172459,172476),(172537,172459,172476,172518),(175051,174981,174987,175002),(175053,174987,175002,175051),(176277,176211,176238,176259),(182713,182647,182661,182668),(195672,195607,195637,195658),(196723,196654,196666,196693),(201432,201366,201414,201417),(206697,206629,206649,206667),(210156,210084,210126,210129),(212286,212218,212239,212272),(216037,215964,215974,216009),(216042,215974,216009,216037),(222798,222727,222742,222774),(225612,225528,225529,225574),(225613,225529,225574,225612),(230233,230166,230188,230194),(232278,232212,232243,232246),(233382,233317,233356,233376),(236593,236527,236569,236578),(237838,237771,237811,237814),(238204,238116,238129,238174),(238207,238129,238174,238204),(242923,242854,242862,242871),(242929,242862,242871,242923),(252457,252391,252402,252429),(258408,258337,258367,258384),(260703,260637,260646,260694),(261186,261121,261129,261157),(263266,263194,263248,263253),(264013,263922,263952,263967),(264018,263952,263967,264013),(267642,267574,267579,267603),(267652,267579,267603,267642),(269389,269319,269331,269353),(269923,269854,269896,269899),(278737,278656,278662,278686),(278739,278662,278686,278737),(283728,283656,283669,283707),(293433,293359,293386,293388),(299982,299911,299929,299953),(305682,305614,305628,305652),(308566,308499,308503,308547),(308574,308503,308547,308566),(314766,314698,314721,314734),(319368,319302,319342,319351),(322297,322219,322252,322258),(329967,329898,329923,329949),(331573,331503,331507,331534),(331578,331507,331534,331573),(341733,341664,341673,341692),(343819,343753,343791,343809),(344877,344812,344814,344829),(344883,344814,344829,344877),(346651,346584,346606,346639),(362862,362796,362806,362817),(362872,362806,362817,362862),(362893,362817,362862,362872),(363286,363216,363231,363247),(363528,363457,363463,363507),(363532,363463,363507,363528),(367527,367462,367474,367482),(371142,371077,371091,371128),(373452,373387,373396,373446),(373464,373396,373446,373452),(379063,378997,379021,379054),(379224,379158,379161,379198),(379227,379161,379198,379224),(379854,379788,379836,379849),(380206,380122,380143,380164),(380211,380143,380164,380206),(382194,382126,382141,382176),(383782,383704,383743,383751),(387654,387589,387606,387628),(393582,393507,393513,393549),(393591,393513,393549,393582),(395658,395592,395623,395649),(403771,403696,403738,403746),(406099,406032,406044,406078),(417708,417643,417678,417684),(429549,429484,429522,429538),(430536,430467,430479,430488),(430552,430479,430488,430536),(430557,430488,430536,430552),(432294,432228,432231,432238),(432306,432231,432238,432294),(432324,432238,432294,432306),(433506,433414,433434,433441),(433507,433434,433441,433506),(433513,433441,433506,433507),(435079,435007,435043,435061),(435478,435406,435436,435451),(440107,440041,440044,440061),(440113,440044,440061,440107),(444741,444672,444691,444723),(447681,447607,447642,447664),(463086,463017,463023,463077),(463093,463023,463077,463086),(467382,467317,467329,467341),(468661,468582,468601,468607),(468672,468607,468661,468663),(487809,487732,487761,487794),(488874,488806,488818,488844),(488883,488818,488844,488874),(493681,493611,493632,493639),(495193,495127,495139,495147),(495211,495139,495147,495193),(495214,495147,495193,495211),(497038,496962,496987,497023),(497232,497163,497212,497217),(505977,505903,505926,505942),(507192,507124,507144,507163),(510891,510819,510822,510876),(510898,510822,510876,510891),(514047,513982,514012,514021),(515739,515662,515692,515704),(517114,517041,517078,517083),(520368,520303,520318,520333),(521907,521839,521847,521863)]
private def sparse1 : Cases := [(5399,5331,5349,5381),(5415,5349,5381,5399),(13121,13056,13077,13100),(17285,17207,17237,17244),(19041,18971,18974,19010),(19046,18974,19010,19041),(34250,34182,34224,34229),(37766,37701,37734,37740),(38361,38294,38307,38355),(40139,40065,40109,40121),(41912,41841,41855,41904),(41925,41855,41904,41912),(43446,43380,43394,43419),(43464,43394,43419,43446),(43917,43847,43881,43884),(55542,55467,55497,55500),(63129,63062,63065,63066),(63132,63065,63066,63129),(63134,63066,63129,63132),(66536,66467,66485,66489),(66554,66485,66489,66536),(66564,66489,66536,66554),(66762,66692,66704,66740),(67946,67875,67911,67916),(68816,68724,68759,68765),(68826,68759,68765,68816),(68834,68765,68816,68826),(70191,70125,70146,70172),(72720,72645,72651,72662),(72725,72651,72662,72720),(75122,75050,75062,75090),(77925,77859,77877,77915),(82760,82695,82707,82739),(83361,83294,83325,83334),(87386,87320,87347,87369),(88355,88289,88316,88322),(94502,94425,94434,94436),(94506,94434,94436,94502),(94509,94436,94502,94506),(95945,95880,95897,95909),(103286,103221,103227,103251),(107924,107859,107876,107907),(123579,123512,123530,123555),(132887,132821,132834,132852),(138156,138090,138101,138105),(138170,138105,138156,138162),(140480,140412,140439,140456),(141341,141272,141327,141329),(145106,145035,145062,145065),(145130,145065,145106,145125),(145589,145524,145554,145581),(147029,146961,146984,146990),(154401,154326,154332,154370),(154404,154332,154370,154401),(154692,154617,154629,154649),(154701,154629,154649,154692),(154719,154649,154692,154701),(156572,156495,156512,156515),(156579,156512,156515,156572),(156606,156515,156572,156579),(162251,162170,162195,162207),(162261,162195,162207,162251),(163769,163704,163707,163757),(167106,167039,167045,167084),(167120,167045,167084,167106),(167262,167172,167186,167189),(167264,167186,167189,167262),(167267,167189,167262,167264),(173814,173741,173750,173777),(173822,173750,173777,173814),(187520,187455,187476,187494),(189584,189516,189534,189557),(191504,191421,191441,191475),(191511,191441,191475,191504),(192617,192537,192546,192554),(192620,192546,192554,192617),(192624,192554,192617,192620),(192846,192764,192782,192786),(192851,192782,192786,192846),(192854,192786,192846,192851),(195617,195540,195579,195581),(195669,195581,195617,195620),(197459,197394,197430,197444),(204866,204801,204816,204849),(209511,209442,209450,209477),(209529,209450,209477,209511),(209549,209477,209511,209529),(210141,210072,210107,210114),(212147,212076,212120,212126),(221082,221015,221054,221057),(229406,229337,229344,229347),(229410,229344,229347,229406),(229415,229347,229406,229410),(230975,230897,230912,230946),(231002,230912,230946,230975),(231015,230946,230975,231002),(231470,231395,231437,231440),(235224,235152,235176,235191),(238166,238100,238125,238152),(238340,238275,238284,238302),(245376,245310,245351,245360),(251667,251595,251610,251637),(251676,251610,251637,251667),(253412,253346,253355,253392),(254570,254496,254522,254540),(255677,255611,255645,255659),(256122,256056,256070,256092),(258414,258344,258350,258365),(258425,258350,258365,258414),(258431,258365,258414,258425),(258882,258806,258812,258837),(258884,258812,258837,258882),(260795,260724,260754,260780),(264960,264890,264896,264927),(264962,264896,264927,264960),(266087,266012,266022,266040),(266090,266022,266040,266087),(271272,271197,271247,271259),(272571,272505,272541,272550),(274296,274229,274254,274265),(276261,276189,276236,276239),(276420,276344,276345,276371),(276432,276345,276371,276420),(276441,276371,276420,276432),(277644,277572,277596,277601),(280442,280367,280380,280424),(280449,280380,280424,280442),(280835,280766,280782,280790),(284360,284295,284324,284327),(287079,287012,287019,287034),(303654,303585,303615,303626),(306326,306255,306270,306281),(306339,306270,306281,306326),(306351,306281,306326,306339),(307337,307262,307289,307316),(311195,311117,311127,311147),(311201,311127,311147,311195),(317027,316962,316965,317019),(317031,316965,317019,317027),(323654,323570,323577,323595),(323657,323577,323595,323654),(323660,323595,323654,323657),(323826,323756,323789,323807),(326555,326484,326504,326532),(335450,335379,335399,335435),(335834,335739,335751,335766),(335835,335751,335766,335834),(335844,335766,335834,335835),(336500,336429,336440,336456),(336506,336440,336456,336500),(336521,336456,336500,336506),(337212,337142,337172,337175),(338217,338132,338154,338162),(338232,338154,338162,338217),(338235,338162,338217,338232),(340475,340406,340436,340440),(342932,342866,342870,342875),(342935,342870,342875,342932),(343527,343461,343475,343485),(343542,343475,343485,343527),(344171,344100,344126,344160),(344907,344831,344877,344880),(348122,348056,348092,348102),(351887,351821,351851,351866),(353936,353861,353901,353916),(360407,360327,360359,360365),(361232,361167,361196,361212),(364377,364310,364341,364352),(365651,365585,365612,365636),(367721,367655,367704,367712),(368052,367986,368019,368024),(372756,372689,372695,372725),(372761,372695,372725,372756),(374456,374385,374406,374415),(374895,374811,374834,374874),(374901,374834,374874,374895),(376394,376326,376346,376380),(387794,387719,387726,387759),(387795,387726,387759,387794),(394616,394551,394559,394607),(398907,398835,398856,398861),(398922,398856,398861,398907),(406034,405969,406001,406020),(407310,407229,407256,407279),(410904,410832,410846,410859),(411821,411756,411804,411812),(412740,412674,412694,412716),(420479,420411,420425,420435),(425847,425780,425814,425832),(426932,426854,426876,426897),(426950,426876,426897,426932),(428166,428097,428105,428121),(428177,428105,428121,428166),(428187,428121,428166,428177),(428534,428465,428481,428496),(428546,428481,428496,428534),(438572,438507,438531,438549),(443085,443006,443036,443057),(447947,447879,447896,447917),(447995,447917,447947,447956),(452346,452276,452300,452301),(456942,456867,456875,456881),(456956,456875,456881,456942),(456969,456881,456942,456956),(460911,460842,460869,460890),(461919,461840,461856,461871),(461921,461856,461871,461919),(464582,464505,464537,464556),(465011,464946,464969,465002),(466001,465935,465947,465960),(467822,467745,467769,467799),(468857,468792,468809,468851),(473142,473075,473085,473090),(473162,473090,473142,473147),(474554,474482,474485,474507),(474555,474485,474507,474554),(477836,477770,477777,477831),(492717,492647,492666,492689),(496595,496530,496542,496572),(497387,497321,497334,497346),(497997,497930,497937,497939),(500867,500799,500807,500834),(506162,506096,506130,506136),(509426,509360,509399,509409),(513539,513462,513465,513476),(513540,513465,513476,513539),(513542,513476,513539,513540),(515082,515016,515021,515061),(516870,516800,516821,516855),(520236,520164,520202,520214)]
private def sparse2 : Cases := [(1237,1163,1198,1232),(2407,2303,2342,2345),(2428,2345,2407,2408),(5405,5330,5363,5395),(11969,11893,11933,11935),(20998,20920,20930,20984),(21238,21164,21208,21215),(25337,25262,25297,25309),(30232,30157,30167,30170),(30244,30170,30232,30238),(30602,30523,30548,30565),(32114,32038,32044,32072),(32117,32044,32072,32114),(39169,39085,39100,39113),(39178,39100,39113,39169),(44518,44425,44462,44467),(52027,51953,51965,52015),(52043,51965,52015,52027),(64643,64555,64559,64588),(64645,64559,64588,64643),(71539,71464,71512,71518),(72953,72874,72887,72910),(72967,72887,72910,72953),(77984,77903,77920,77939),(105434,105344,105358,105367),(105440,105358,105367,105434),(105442,105367,105434,105440),(111157,111083,111112,111130),(112150,112069,112073,112097),(112160,112073,112097,112150),(118010,117937,117955,118007),(129100,129025,129032,129065),(129898,129823,129835,129850),(129923,129835,129850,129898),(129925,129850,129898,129923),(133663,133589,133603,133640),(152632,152549,152558,152597),(152642,152558,152597,152632),(157177,157090,157108,157133),(157190,157108,157133,157177),(157582,157505,157540,157553),(191035,190957,190964,190972),(191038,190964,190972,191035),(191048,190972,191035,191038),(191398,191323,191377,191387),(195670,195595,195628,195643),(206207,206122,206128,206147),(206218,206128,206147,206207),(206224,206147,206207,206218),(208279,208199,208240,208250),(214375,214297,214309,214348),(241273,241193,241195,241199),(241274,241195,241199,241273),(241289,241199,241273,241274),(253760,253684,253712,253735),(255667,255592,255602,255617),(261772,261694,261727,261740),(280817,280735,280747,280798),(280823,280747,280798,280817),(285157,285083,285113,285128),(294167,294083,294097,294118),(294173,294097,294118,294167),(298130,298054,298094,298108),(308180,308104,308143,308150),(312452,312367,312394,312410),(345019,344944,344977,344992),(348613,348535,348545,348557),(351614,351538,351550,351569),(381067,380993,381008,381050),(393734,393655,393677,393695),(408707,408628,408629,408685),(408727,408629,408685,408707),(423947,423872,423914,423940),(425548,425470,425480,425513),(436733,436642,436658,436663),(436738,436658,436663,436733),(436742,436663,436733,436738),(440777,440698,440713,440719),(442553,442475,442519,442538),(451132,451057,451072,451094),(453010,452935,452957,452984),(469304,469229,469255,469258),(469328,469255,469258,469304),(476782,476707,476738,476759),(477397,477319,477320,477377),(477398,477320,477377,477397),(478003,477929,477938,477959),(478829,478754,478793,478817),(485867,485789,485812,485849),(486869,486784,486794,486839),(486889,486794,486839,486869),(497719,497644,497645,497650),(497728,497645,497650,497719),(497735,497650,497719,497728),(502958,502873,502927,502933),(510643,510563,510577,510604),(510655,510577,510604,510643),(511748,511672,511687,511739),(514063,513985,514018,514024),(518113,518038,518050,518053),(518144,518053,518113,518122)]
private def sparse3 : Cases := [(3807,3727,3732,3747),(3808,3732,3747,3807),(15511,15423,15445,15451),(15520,15445,15451,15511),(15526,15451,15511,15520),(42745,42667,42670,42688),(42747,42670,42688,42745),(77056,76951,76968,77002),(77061,76968,77002,77056),(90723,90648,90678,90718),(91086,91012,91033,91051),(102747,102655,102675,102681),(102760,102675,102681,102747),(102768,102681,102747,102760),(112771,112696,112708,112737),(112785,112708,112737,112771),(115747,115671,115692,115713),(162643,162561,162601,162606),(169176,169102,169116,169153),(170418,170343,170352,170373),(170430,170352,170373,170418),(178092,178017,178018,178048),(178095,178018,178048,178092),(188695,188620,188635,188677),(188713,188635,188677,188695),(190305,190231,190246,190275),(199065,198982,199005,199033),(206302,206223,206226,206278),(206311,206226,206278,206302),(207676,207600,207615,207667),(230580,230506,230523,230530),(245218,245145,245176,245191),(249081,249006,249012,249063),(249087,249012,249063,249081),(254047,253972,253980,254032),(254053,253980,254032,254047),(263095,263016,263062,263073),(282780,282703,282726,282747),(292848,292773,292815,292836),(305221,305145,305170,305185),(312703,312616,312622,312627),(312705,312622,312627,312703),(312711,312627,312703,312705),(314550,314461,314488,314530),(316707,316630,316666,316672),(323007,322933,322936,322986),(323016,322936,322986,323007),(323958,323883,323890,323911),(323965,323890,323911,323958),(324711,324637,324673,324690),(326550,326467,326481,326508),(337528,337455,337461,337465),(344283,344205,344226,344235),(345786,345712,345765,345777),(359563,359476,359533,359542),(366781,366708,366721,366738),(366802,366721,366738,366781),(381885,381808,381817,381858),(393891,393808,393816,393858),(393892,393816,393858,393891),(404896,404820,404847,404868),(429807,429730,429750,429765),(453496,453423,453441,453481),(455791,455716,455740,455770),(478512,478437,478495,478498),(489970,489888,489900,489933),(491853,491776,491805,491812),(497238,497163,497203,497208),(502390,502311,502330,502362),(522058,521985,522030,522048),(523636,523552,523572,523593)]
private def sparse4 : Cases := [(30650,30569,30630,30633),(36801,36696,36701,36731),(36809,36701,36731,36801),(57825,57738,57771,57803),(62793,62711,62759,62778),(112781,112700,112721,112761),(157881,157799,157839,157845),(163584,163500,163529,163535),(243138,243045,243089,243114),(272933,272840,272876,272883),(282495,282413,282426,282461),(284823,284736,284786,284789),(285990,285891,285930,285954),(304325,304241,304278,304311),(304509,304418,304428,304449),(304523,304428,304449,304509),(305810,305726,305760,305781),(369840,369759,369780,369813),(380955,380874,380885,380931),(392289,392204,392229,392273),(392319,392229,392273,392289),(422915,422828,422835,422853),(422934,422835,422853,422915),(422948,422853,422915,422934),(423470,423384,423390,423423),(423500,423390,423423,423470),(423515,423423,423470,423500),(447819,447729,447749,447791),(459134,459053,459083,459123),(516534,516450,516470,516486)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def span0 : PLift (Done 2326158 4946318 325850 657985) := by
  constructor
  have h : (check 2325902 524288 325850 393633 8 sparse0 && (check 2849934 524288 393633 460613 8 sparse1 && (check 3373966 524288 460613 526929 9 sparse2 && (check 3897998 524288 526929 592763 9 sparse3 && check 4422030 524288 592763 657985 10 sparse4)))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact (merge (merge (segment 2325902 524288 325850 393633 8 sparse0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.1) (segment 2849934 524288 393633 460613 8 sparse1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.1)) (merge (segment 3373966 524288 460613 526929 9 sparse2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.1) (merge (segment 3897998 524288 526929 592763 9 sparse3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.1) (segment 4422030 524288 592763 657985 10 sparse4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.2))))
private def sparse5 : Cases := [(37931,37849,37879,37883),(40424,40339,40343,40394),(40436,40343,40394,40424),(44713,44629,44669,44671),(80062,79973,80033,80042),(105548,105467,105487,105511),(113728,113644,113651,113714),(128887,128798,128849,128872),(132046,131962,132031,132037),(172724,172633,172664,172693),(204038,203944,203984,204013),(225911,225818,225889,225892),(229381,229298,229337,229352),(272632,272549,272594,272597),(308668,308584,308594,308623),(338527,338441,338491,338513),(349789,349697,349708,349736),(349799,349708,349736,349789),(369689,369604,369626,369673),(405859,405761,405802,405808),(448531,448444,448457,448478),(490948,490861,490877,490889),(498896,498809,498827,498883),(510353,510268,510293,510299),(513733,513652,513677,513718),(522997,522896,522898,522949),(523001,522898,522949,522997)]
private def sparse6 : Cases := [(63651,63562,63564,63630),(63657,63564,63630,63651),(88566,88456,88467,88512),(88570,88467,88512,88566),(124350,124255,124284,124285),(171135,171036,171051,171105),(179604,179514,179529,179587),(222775,222684,222712,222717),(269976,269884,269940,269955),(290040,289947,290001,290019),(290530,290431,290499,290505),(377521,377424,377439,377491),(377536,377439,377491,377521),(432760,432670,432672,432726),(432762,432672,432726,432760),(470962,470871,470884,470941),(511377,511281,511299,511317),(520717,520627,520699,520707)]
private def sparse7 : Cases := [(64484,64395,64403,64434),(124517,124419,124440,124487),(168177,168083,168092,168122),(168188,168092,168122,168177),(243698,243609,243615,243630),(248507,248405,248444,248490),(292358,292257,292292,292328),(317517,317412,317418,317468),(317529,317418,317468,317517),(357624,357527,357552,357557),(415563,415472,415538,415544)]
private def sparse8 : Cases := [(62738,62642,62693,62726),(106205,106112,106133,106171),(127198,127108,127115,127165),(127207,127115,127165,127198),(159275,159185,159248,159266),(165035,164942,164977,165001),(191216,191126,191168,191182),(292045,291953,291985,292000),(295045,294956,294967,294970),(295063,294970,295045,295048),(351266,351163,351175,351200),(351268,351175,351200,351266),(361822,361727,361768,361793),(471101,471010,471052,471076),(482795,482702,482723,482726),(496313,496222,496253,496298)]
private def sparse9 : Cases := [(1494,1399,1468,1473),(191259,191169,191226,191244),(246469,246379,246411,246454),(291751,291661,291676,291733),(312190,312100,312145,312156),(318420,318331,318360,318408),(319593,319485,319504,319563),(319596,319504,319563,319593),(382780,382690,382695,382735),(382785,382695,382735,382780),(391368,391279,391291,391324),(395820,395731,395764,395808),(420834,420741,420745,420768),(420840,420745,420768,420834),(446914,446823,446839,446865),(446928,446839,446865,446914)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def span5 : PLift (Done 4946318 7566478 657985 978738) := by
  constructor
  have h : (check 4946062 524288 657985 722863 10 sparse5 && (check 5470094 524288 722863 787380 11 sparse6 && (check 5994126 524288 787380 851484 11 sparse7 && (check 6518158 524288 851484 915238 11 sparse8 && check 7042190 524288 915238 978738 11 sparse9)))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact (merge (merge (segment 4946062 524288 657985 722863 10 sparse5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.1) (segment 5470094 524288 722863 787380 11 sparse6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.1)) (merge (segment 5994126 524288 787380 851484 11 sparse7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.1) (merge (segment 6518158 524288 851484 915238 11 sparse8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.1) (segment 7042190 524288 915238 978738 11 sparse9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.2))))
private def sparse10 : Cases := [(35862,35759,35766,35843),(35871,35766,35843,35862),(67802,67703,67751,67769),(300569,300464,300503,300533)]
private def sparse11 : Cases := [(311614,311516,311572,311585),(435689,435584,435589,435599),(435695,435589,435599,435689),(435704,435599,435689,435695),(465454,465356,465409,465437)]
private def sparse12 : Cases := [(64054,63957,63975,64032),(211813,211707,211720,211795),(211818,211720,211795,211813),(304008,303909,303918,303994)]
private def sparse13 : Cases := [(85293,85182,85212,85236),(205580,205475,205547,205550),(221780,221673,221723,221768),(323243,323136,323147,323201)]
private def sparse14 : Cases := []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def span10 : PLift (Done 7566478 10186638 978738 1292765) := by
  constructor
  have h : (check 7566222 524288 978738 1041965 12 sparse10 && (check 8090254 524288 1041965 1105003 12 sparse11 && (check 8614286 524288 1105003 1167889 12 sparse12 && (check 9138318 524288 1167889 1230414 13 sparse13 && check 9662350 524288 1230414 1292765 13 sparse14)))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact (merge (merge (segment 7566222 524288 978738 1041965 12 sparse10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.1) (segment 8090254 524288 1041965 1105003 12 sparse11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.1)) (merge (segment 8614286 524288 1105003 1167889 12 sparse12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.1) (merge (segment 9138318 524288 1167889 1230414 13 sparse13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.1) (segment 9662350 524288 1230414 1292765 13 sparse14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.2))))
private def sparse15 : Cases := [(92896,92788,92811,92839),(229384,229258,229267,229279),(229396,229267,229279,229384),(229414,229279,229384,229396),(438397,438283,438339,438379)]
private def sparse16 : Cases := [(458231,458114,458154,458160),(510069,509937,509967,510006),(510081,509967,510006,510069),(510114,510006,510069,510081)]
private def sparse17 : Cases := [(412085,411980,411998,412054)]
private def sparse18 : Cases := []
private def sparse19 : Cases := [(48774,48653,48674,48723),(307725,307575,307634,307650)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def span15 : PLift (Done 10186638 12806798 1292765 0) := by
  constructor
  have h : (check 10186382 524288 1292765 0 13 sparse15 && (check 10710414 524288 0 0 13 sparse16 && (check 11234446 524288 0 0 13 sparse17 && (check 11758478 524288 0 0 14 sparse18 && check 12282510 524288 0 0 14 sparse19)))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact (merge (merge (segment 10186382 524288 1292765 0 13 sparse15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.1) (segment 10710414 524288 0 0 13 sparse16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.1)) (merge (segment 11234446 524288 0 0 13 sparse17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.1) (merge (segment 11758478 524288 0 0 14 sparse18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.1) (segment 12282510 524288 0 0 14 sparse19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.2))))
private def sparse20 : Cases := []
private def sparse21 : Cases := []
private def sparse22 : Cases := []
private def sparse23 : Cases := [(422932,422810,422840,422863)]
private def sparse24 : Cases := []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def span20 : PLift (Done 12806798 15426958 0 0) := by
  constructor
  have h : (check 12806542 524288 0 0 14 sparse20 && (check 13330574 524288 0 0 14 sparse21 && (check 13854606 524288 0 0 15 sparse22 && (check 14378638 524288 0 0 15 sparse23 && check 14902670 524288 0 0 15 sparse24)))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact (merge (merge (segment 12806542 524288 0 0 14 sparse20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.1) (segment 13330574 524288 0 0 14 sparse21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.1)) (merge (segment 13854606 524288 0 0 15 sparse22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.1) (merge (segment 14378638 524288 0 0 15 sparse23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.1) (segment 14902670 524288 0 0 15 sparse24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.2))))
private def sparse25 : Cases := []
private def sparse26 : Cases := []
private def sparse27 : Cases := [(427188,427062,427078,427158)]
private def sparse28 : Cases := []
private def sparse29 : Cases := []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def span25 : PLift (Done 15426958 18047118 0 0) := by
  constructor
  have h : (check 15426702 524288 0 0 15 sparse25 && (check 15950734 524288 0 0 15 sparse26 && (check 16474766 524288 0 0 15 sparse27 && (check 16998798 524288 0 0 16 sparse28 && check 17522830 524288 0 0 16 sparse29)))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact (merge (merge (segment 15426702 524288 0 0 15 sparse25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.1) (segment 15950734 524288 0 0 15 sparse26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.1)) (merge (segment 16474766 524288 0 0 15 sparse27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.1) (merge (segment 16998798 524288 0 0 16 sparse28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.1) (segment 17522830 524288 0 0 16 sparse29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.2))))
private def sparse30 : Cases := []
private def sparse31 : Cases := [(473844,473714,473744,473832)]
private def sparse32 : Cases := [(295144,295015,295082,295118)]
private def sparse33 : Cases := []
private def sparse34 : Cases := []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def span30 : PLift (Done 18047118 20667278 0 0) := by
  constructor
  have h : (check 18046862 524288 0 0 16 sparse30 && (check 18570894 524288 0 0 16 sparse31 && (check 19094926 524288 0 0 16 sparse32 && (check 19618958 524288 0 0 16 sparse33 && check 20142990 524288 0 0 17 sparse34)))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact (merge (merge (segment 18046862 524288 0 0 16 sparse30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.1) (segment 18570894 524288 0 0 16 sparse31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.1)) (merge (segment 19094926 524288 0 0 16 sparse32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.1) (merge (segment 19618958 524288 0 0 16 sparse33 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.1) (segment 20142990 524288 0 0 17 sparse34 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.2))))
private def sparse35 : Cases := []
private def sparse36 : Cases := []
private def sparse37 : Cases := []
private def sparse38 : Cases := []
private def sparse39 : Cases := []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def span35 : PLift (Done 20667278 23287438 0 0) := by
  constructor
  have h : (check 20667022 524288 0 0 17 sparse35 && (check 21191054 524288 0 0 17 sparse36 && (check 21715086 524288 0 0 17 sparse37 && (check 22239118 524288 0 0 17 sparse38 && check 22763150 524288 0 0 17 sparse39)))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact (merge (merge (segment 20667022 524288 0 0 17 sparse35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.1) (segment 21191054 524288 0 0 17 sparse36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.1)) (merge (segment 21715086 524288 0 0 17 sparse37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.1) (merge (segment 22239118 524288 0 0 17 sparse38 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.1) (segment 22763150 524288 0 0 17 sparse39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.2))))
private def sparse40 : Cases := []
private def sparse41 : Cases := []
private def sparse42 : Cases := []
private def sparse43 : Cases := []
private def sparse44 : Cases := []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def span40 : PLift (Done 23287438 25907598 0 0) := by
  constructor
  have h : (check 23287182 524288 0 0 17 sparse40 && (check 23811214 524288 0 0 17 sparse41 && (check 24335246 524288 0 0 18 sparse42 && (check 24859278 524288 0 0 18 sparse43 && check 25383310 524288 0 0 18 sparse44)))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact (merge (merge (segment 23287182 524288 0 0 17 sparse40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.1) (segment 23811214 524288 0 0 17 sparse41 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.1)) (merge (segment 24335246 524288 0 0 18 sparse42 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.1) (merge (segment 24859278 524288 0 0 18 sparse43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.1) (segment 25383310 524288 0 0 18 sparse44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.2))))
private def sparse45 : Cases := []
private def sparse46 : Cases := []
private def sparse47 : Cases := []
private def sparse48 : Cases := []
private def sparse49 : Cases := []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def span45 : PLift (Done 25907598 28527758 0 0) := by
  constructor
  have h : (check 25907342 524288 0 0 18 sparse45 && (check 26431374 524288 0 0 18 sparse46 && (check 26955406 524288 0 0 18 sparse47 && (check 27479438 524288 0 0 18 sparse48 && check 28003470 524288 0 0 18 sparse49)))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact (merge (merge (segment 25907342 524288 0 0 18 sparse45 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.1) (segment 26431374 524288 0 0 18 sparse46 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.1)) (merge (segment 26955406 524288 0 0 18 sparse47 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.1) (merge (segment 27479438 524288 0 0 18 sparse48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.1) (segment 28003470 524288 0 0 18 sparse49 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.2))))
private def sparse50 : Cases := []
private def sparse51 : Cases := []
private def sparse52 : Cases := []
private def sparse53 : Cases := []
private def sparse54 : Cases := []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def span50 : PLift (Done 28527758 31147918 0 0) := by
  constructor
  have h : (check 28527502 524288 0 0 19 sparse50 && (check 29051534 524288 0 0 19 sparse51 && (check 29575566 524288 0 0 19 sparse52 && (check 30099598 524288 0 0 19 sparse53 && check 30623630 524288 0 0 19 sparse54)))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact (merge (merge (segment 28527502 524288 0 0 19 sparse50 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.1) (segment 29051534 524288 0 0 19 sparse51 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.1)) (merge (segment 29575566 524288 0 0 19 sparse52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.1) (merge (segment 30099598 524288 0 0 19 sparse53 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.1) (segment 30623630 524288 0 0 19 sparse54 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.2))))
private def sparse55 : Cases := []
private def sparse56 : Cases := []
private def sparse57 : Cases := []
private def sparse58 : Cases := []
private def sparse59 : Cases := []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def span55 : PLift (Done 31147918 33768078 0 0) := by
  constructor
  have h : (check 31147662 524288 0 0 19 sparse55 && (check 31671694 524288 0 0 19 sparse56 && (check 32195726 524288 0 0 19 sparse57 && (check 32719758 524288 0 0 19 sparse58 && check 33243790 524288 0 0 20 sparse59)))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact (merge (merge (segment 31147662 524288 0 0 19 sparse55 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.1) (segment 31671694 524288 0 0 19 sparse56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.1)) (merge (segment 32195726 524288 0 0 19 sparse57 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.1) (merge (segment 32719758 524288 0 0 19 sparse58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.1) (segment 33243790 524288 0 0 20 sparse59 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.2))))
private def sparse60 : Cases := []
private def sparse61 : Cases := []
private def sparse62 : Cases := []
private def sparse63 : Cases := []
private def sparse64 : Cases := []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def span60 : PLift (Done 33768078 36388238 0 0) := by
  constructor
  have h : (check 33767822 524288 0 0 20 sparse60 && (check 34291854 524288 0 0 20 sparse61 && (check 34815886 524288 0 0 20 sparse62 && (check 35339918 524288 0 0 20 sparse63 && check 35863950 524288 0 0 20 sparse64)))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact (merge (merge (segment 33767822 524288 0 0 20 sparse60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.1) (segment 34291854 524288 0 0 20 sparse61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.1)) (merge (segment 34815886 524288 0 0 20 sparse62 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.1) (merge (segment 35339918 524288 0 0 20 sparse63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.1) (segment 35863950 524288 0 0 20 sparse64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.2))))
private def sparse65 : Cases := []
private def sparse66 : Cases := []
private def sparse67 : Cases := []
private def sparse68 : Cases := []
private def sparse69 : Cases := []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def span65 : PLift (Done 36388238 39008398 0 0) := by
  constructor
  have h : (check 36387982 524288 0 0 20 sparse65 && (check 36912014 524288 0 0 20 sparse66 && (check 37436046 524288 0 0 20 sparse67 && (check 37960078 524288 0 0 21 sparse68 && check 38484110 524288 0 0 21 sparse69)))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact (merge (merge (segment 36387982 524288 0 0 20 sparse65 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.1) (segment 36912014 524288 0 0 20 sparse66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.1)) (merge (segment 37436046 524288 0 0 20 sparse67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.1) (merge (segment 37960078 524288 0 0 21 sparse68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.1) (segment 38484110 524288 0 0 21 sparse69 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.2))))
private def sparse70 : Cases := []
private def sparse71 : Cases := []
private def sparse72 : Cases := []
private def sparse73 : Cases := []
private def sparse74 : Cases := []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def span70 : PLift (Done 39008398 41628558 0 0) := by
  constructor
  have h : (check 39008142 524288 0 0 21 sparse70 && (check 39532174 524288 0 0 21 sparse71 && (check 40056206 524288 0 0 21 sparse72 && (check 40580238 524288 0 0 21 sparse73 && check 41104270 524288 0 0 21 sparse74)))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact (merge (merge (segment 39008142 524288 0 0 21 sparse70 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.1) (segment 39532174 524288 0 0 21 sparse71 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.1)) (merge (segment 40056206 524288 0 0 21 sparse72 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.1) (merge (segment 40580238 524288 0 0 21 sparse73 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.1) (segment 41104270 524288 0 0 21 sparse74 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.2))))
private def sparse75 : Cases := []
private def sparse76 : Cases := []
private def sparse77 : Cases := []
private def sparse78 : Cases := []
private def sparse79 : Cases := []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def span75 : PLift (Done 41628558 44248718 0 0) := by
  constructor
  have h : (check 41628302 524288 0 0 21 sparse75 && (check 42152334 524288 0 0 21 sparse76 && (check 42676366 524288 0 0 21 sparse77 && (check 43200398 524288 0 0 21 sparse78 && check 43724430 524288 0 0 22 sparse79)))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact (merge (merge (segment 41628302 524288 0 0 21 sparse75 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.1) (segment 42152334 524288 0 0 21 sparse76 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.1)) (merge (segment 42676366 524288 0 0 21 sparse77 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.1) (merge (segment 43200398 524288 0 0 21 sparse78 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.1) (segment 43724430 524288 0 0 22 sparse79 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.2))))
private def sparse80 : Cases := []
private def sparse81 : Cases := []
private def sparse82 : Cases := []
private def sparse83 : Cases := []
private def sparse84 : Cases := []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def span80 : PLift (Done 44248718 46868878 0 0) := by
  constructor
  have h : (check 44248462 524288 0 0 22 sparse80 && (check 44772494 524288 0 0 22 sparse81 && (check 45296526 524288 0 0 22 sparse82 && (check 45820558 524288 0 0 22 sparse83 && check 46344590 524288 0 0 22 sparse84)))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact (merge (merge (segment 44248462 524288 0 0 22 sparse80 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.1) (segment 44772494 524288 0 0 22 sparse81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.1)) (merge (segment 45296526 524288 0 0 22 sparse82 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.1) (merge (segment 45820558 524288 0 0 22 sparse83 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.1) (segment 46344590 524288 0 0 22 sparse84 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.2))))
private def sparse85 : Cases := []
private def sparse86 : Cases := []
private def sparse87 : Cases := []
private def sparse88 : Cases := []
private def sparse89 : Cases := []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def span85 : PLift (Done 46868878 49489038 0 0) := by
  constructor
  have h : (check 46868622 524288 0 0 22 sparse85 && (check 47392654 524288 0 0 22 sparse86 && (check 47916686 524288 0 0 22 sparse87 && (check 48440718 524288 0 0 22 sparse88 && check 48964750 524288 0 0 22 sparse89)))) = true := by decide +kernel
  simp only [Bool.and_eq_true] at h
  exact (merge (merge (segment 46868622 524288 0 0 22 sparse85 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.1) (segment 47392654 524288 0 0 22 sparse86 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.1)) (merge (segment 47916686 524288 0 0 22 sparse87 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.1) (merge (segment 48440718 524288 0 0 22 sparse88 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.1) (segment 48964750 524288 0 0 22 sparse89 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.2.2.2.2))))
private def sparse90 : Cases := []
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private def span90 : PLift (Done 49489038 50000000 0 0) := by
  constructor
  have h : check 49488782 511218 0 0 22 sparse90 = true := by decide +kernel
  exact (segment 49488782 511218 0 0 22 sparse90 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h)
private theorem full : Done 2326158 50000000 325850 0 :=
  (merge (merge (merge (merge span0.down span5.down) (merge span10.down span15.down)) (merge (merge span20.down span25.down) (merge span30.down (merge span35.down span40.down)))) (merge (merge (merge span45.down span50.down) (merge span55.down (merge span60.down span65.down))) (merge (merge span70.down span75.down) (merge span80.down (merge span85.down span90.down)))))
end BJ
open BJ

theorem OMA.solution : OMA.R_oeis_a288244_R1_H1_R1_H2_R1.H2 := by
  intro k hlow hhigh hk
  have hr : base 2326158 = 325850 := IndexedGaps.rank
  have start : x 2326158 ≤ P (k+2) :=
    (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp (hr.le.trans (by omega))
  have avoid : k ∉ excluded := by
    intro he
    rcases Finset.mem_insert.mp he with h|h
    · omega
    · exact hk h
  exact (full (Or.inr hr)).2 k avoid start (lt_of_lt_of_le hhigh (by decide))
