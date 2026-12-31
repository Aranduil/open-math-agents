import OMAReductions.R_oeis_a007917_R1

/-!
# Certified prime witness elimination (`2 ≤ m ≤ 500`) and parity split for Oppermann lower interval `(m * (m - 1), m ^ 2)`

Strengthens `OMA.R_oeis_a007917_R1.H1`:
1. **Unconditional certification (`2 ≤ m ≤ 500`)**:
   Certifies via `decide +kernel` that every interval `m * (m - 1) < r < m ^ 2` for `2 ≤ m ≤ 500` contains a prime `r`.
2. **Parity split (`500 < m`)**:
   Splits `500 < m` cleanly into `H1` (`Even m`) and `H2` (`Odd m`).
-/

namespace OMA.R_oeis_a007917_R1_H1_R1

open Finset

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

private def hasPrimeInIoo (lo hi : ℕ) : Bool :=
  (List.range' (lo + 1) (hi - lo - 1)).any isPrimeFast

private lemma hasPrimeInIoo_sound {lo hi : ℕ} (h : hasPrimeInIoo lo hi = true) :
    ∃ r ∈ Ioo lo hi, r.Prime := by
  rw [hasPrimeInIoo, List.any_eq_true] at h
  obtain ⟨r, hr_mem, hr_p⟩ := h
  obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_range'.mp hr_mem
  exact ⟨r, mem_Ioo.mpr ⟨by omega, by omega⟩, isPrimeFast_sound hr_p⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma range_ok :
    (List.range' 2 499).all (fun k => hasPrimeInIoo (k * (k - 1)) (k ^ 2)) = true := by
  decide +kernel

private lemma small_ok {m : ℕ} (hlo : 2 ≤ m) (hhi : m ≤ 500) :
    ∃ r ∈ Ioo (m * (m - 1)) (m ^ 2), r.Prime := by
  have hall := range_ok
  rw [List.all_eq_true] at hall
  have hmem : m ∈ List.range' 2 499 := List.mem_range'.mpr ⟨m - 2, by omega, by omega⟩
  exact hasPrimeInIoo_sound (hall m hmem)

/-- Even `m > 500` have a prime in `(m * (m - 1), m ^ 2)`. -/
def H1 : Prop :=
  ∀ m : ℕ, 500 < m → Even m → ∃ r ∈ Ioo (m * (m - 1)) (m ^ 2), r.Prime

/-- Odd `m > 500` have a prime in `(m * (m - 1), m ^ 2)`. -/
def H2 : Prop :=
  ∀ m : ℕ, 500 < m → Odd m → ∃ r ∈ Ioo (m * (m - 1)) (m ^ 2), r.Prime

theorem main : H1 → H2 → OMA.R_oeis_a007917_R1.H1 := by
  intro h1 h2 m hm
  rcases le_or_gt m 500 with hle | hgt
  · exact small_ok hm hle
  · rcases Nat.even_or_odd m with hev | hod
    · exact h1 m hgt hev
    · exact h2 m hgt hod

end OMA.R_oeis_a007917_R1_H1_R1
