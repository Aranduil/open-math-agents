import OMAReductions.R_oeis_a007921_R2

/-!
# Certified elimination (`1000 < k ≤ 12000`, `6 ∣ k`) and primorial 30-divisibility split for `oeis-a007921.R2.H1`

Strengthens `OMA.R_oeis_a007921_R2.H1` (`∀ k, 1000 < k → Even k → 3 ∣ k → IsPrimeDiff k`):
1. **Unconditional prime-difference certification (`1000 < k ≤ 12000`)**:
   Certifies via `decide +kernel` that every multiple of `6` in `(1000, 12000]` equals `p - q` with `q < 200` and `p = q + k` prime.
2. **Primorial split (`12000 < k`, `6 ∣ k`)**:
   Refines `6 ∣ k` cleanly by `5 ∣ k` (`30 ∣ k` in `H1`) vs `¬ 5 ∣ k` (`H2`).
-/

namespace OMA.R_oeis_a007921_R2_H1_R1

open OMA.S_oeis_a007921

private def noOddDivUp (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
      if n < d * d then true
      else (n % d != 0) && noOddDivUp n (d + 2) fuel

private def isPrimeFast (n : ℕ) : Bool :=
  (n == 2) || (decide (3 ≤ n) && (n % 2 != 0) && noOddDivUp n 3 (Nat.sqrt n))

private lemma noOddDivUp_sound (n : ℕ) :
    ∀ (fuel d : ℕ), Odd d → Nat.sqrt n + 1 ≤ d + 2 * fuel →
      noOddDivUp n d fuel = true →
      ∀ m : ℕ, Odd m → d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ hcov _ m _ hm hmsq _
    have h1 : Nat.sqrt n + 1 ≤ m := by omega
    have h2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have h3 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ m * m := Nat.mul_le_mul h1 h1
    omega
  | succ k ih =>
    intro d hd hcov hres m hm hdm hmsq hdvd
    dsimp only [noOddDivUp] at hres
    split_ifs at hres with hlt
    · have h3 : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hres
      rcases eq_or_lt_of_le hdm with rfl | hlt_m
      · exact hres.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · have hd2 : Odd (d + 2) := by
          obtain ⟨j, rfl⟩ := hd
          exact ⟨j + 1, by ring⟩
        have hdm2 : d + 2 ≤ m := by
          obtain ⟨j, rfl⟩ := hd
          obtain ⟨l, rfl⟩ := hm
          omega
        exact ih (d + 2) hd2 (by omega) hres.2 m hm hdm2 hmsq hdvd

private lemma isPrimeFast_sound {n : ℕ} (h : isPrimeFast n = true) : n.Prime := by
  unfold isPrimeFast at h
  rw [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · exact Nat.prime_two
  · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    rcases h with ⟨⟨hn3, hn2⟩, hno⟩
    by_contra hnp
    have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hm_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_sq : n.minFac * n.minFac ≤ n := by
      simpa [Nat.pow_two] using Nat.minFac_sq_le_self (by omega) hnp
    have hm_ne2 : n.minFac ≠ 2 := by
      rintro heq
      rw [heq] at hm_dvd
      exact hn2 (Nat.mod_eq_zero_of_dvd hm_dvd)
    have hm_odd : Odd n.minFac := Nat.odd_iff.mpr (hm_prime.eq_two_or_odd.resolve_left hm_ne2)
    have hm3 : 3 ≤ n.minFac := by
      have := hm_prime.two_le
      omega
    exact noOddDivUp_sound n (Nat.sqrt n) 3 ⟨1, by ring⟩ (by omega) hno n.minFac hm_odd hm3 hm_sq hm_dvd

private def smallPrimes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

private lemma smallPrimes_ok : smallPrimes.all isPrimeFast = true := by
  decide +kernel

private def hasSmallPrimeDiff (k : ℕ) : Bool :=
  smallPrimes.any (fun q => isPrimeFast (q + k))

private lemma hasSmallPrimeDiff_sound {k : ℕ} (h : hasSmallPrimeDiff k = true) :
    IsPrimeDiff k := by
  rw [hasSmallPrimeDiff, List.any_eq_true] at h
  obtain ⟨q, hq_mem, hqp⟩ := h
  have hall := smallPrimes_ok
  rw [List.all_eq_true] at hall
  exact ⟨q + k, q, isPrimeFast_sound hqp, isPrimeFast_sound (hall q hq_mem), rfl⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma range_ok :
    (List.range' 167 1834).all (fun t => hasSmallPrimeDiff (6 * t)) = true := by
  decide +kernel

private lemma small_ok {k : ℕ} (hlo : 1000 < k) (hhi : k ≤ 12000)
    (hev : Even k) (h3 : 3 ∣ k) : IsPrimeDiff k := by
  obtain ⟨a, ha⟩ := hev
  obtain ⟨b, hb⟩ := h3
  have hk6 : 6 ∣ k := ⟨a - b, by omega⟩
  obtain ⟨t, rfl⟩ := hk6
  have hall := range_ok
  rw [List.all_eq_true] at hall
  have hmem : t ∈ List.range' 167 1834 :=
    List.mem_range'.mpr ⟨t - 167, by omega, by omega⟩
  exact hasSmallPrimeDiff_sound (hall t hmem)

/-- Multiples of 30 above `12000` are differences of two primes. -/
def H1 : Prop :=
  ∀ k : ℕ, 12000 < k → Even k → 3 ∣ k → 5 ∣ k → IsPrimeDiff k

/-- Multiples of 6 not divisible by 5 above `12000` are differences of two primes. -/
def H2 : Prop :=
  ∀ k : ℕ, 12000 < k → Even k → 3 ∣ k → ¬ 5 ∣ k → IsPrimeDiff k

theorem main : H1 → H2 → OMA.R_oeis_a007921_R2.H1 := by
  intro h1 h2 k hlo hev h3
  rcases le_or_gt k 12000 with hle | hgt
  · exact small_ok hlo hle hev h3
  · by_cases h5 : 5 ∣ k
    · exact h1 k hgt hev h3 h5
    · exact h2 k hgt hev h3 h5

end OMA.R_oeis_a007921_R2_H1_R1
