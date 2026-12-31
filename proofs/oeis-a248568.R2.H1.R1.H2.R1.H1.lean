import OMAReductions.R_oeis_a248568_R2_H1_R1_H2_R1

-- Step oeis-a248568.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a248568.R2.H1.R1.H2.R1
-- Credit: @huurou
-- Every odd m with 301 < m ≤ 602 satisfies m + 1 = p + q for distinct primes p < q,
-- contradicting the hypothesis excluding m = (p + q - 1) * s with s.primeFactors ⊆ {p, q} (at s = 1).

private def smallPrimes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 29, 31, 47]

private def checkOdd (j : ℕ) : Bool :=
  let target := 2 * j + 304
  smallPrimes.any fun p =>
    let q := target - p
    decide (p < q) && decide (29 ≤ q) && decide (q < 841) &&
      (List.range 27).all fun d => q % (d + 2) != 0

private lemma checkOdd_all : (List.range 150).all checkOdd = true := by
  decide

private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, Nat.Prime p := by
  intro p hp
  simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma prime_of_no_small_div (n : ℕ) (hlo : 29 ≤ n) (hhi : n < 841)
    (hdiv : (List.range 27).all (fun d => n % (d + 2) != 0) = true) : n.Prime := by
  rw [Nat.prime_def_lt]
  refine ⟨by omega, fun m hmlt hmdvd => ?_⟩
  by_contra hm1
  obtain ⟨k, hk⟩ := hmdvd
  have hm2 : 2 ≤ m := by
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hpos
    · simp at hk; omega
    · omega
  have hk2 : 2 ≤ k := by
    rcases k with _ | _ | k
    · simp at hk; omega
    · simp at hk; omega
    · omega
  have hsmall : ∀ d : ℕ, 2 ≤ d → d < 29 → d ∣ n → False := by
    intro d hd2 hd29 hddvd
    have hmem : d - 2 ∈ List.range 27 := List.mem_range.mpr (by omega)
    have hne := List.all_eq_true.mp hdiv (d - 2) hmem
    have hsub : d - 2 + 2 = d := by omega
    rw [hsub] at hne
    have hmod : n % d = 0 := Nat.mod_eq_zero_of_dvd hddvd
    simp [hmod] at hne
  by_cases hmk : m ≤ k
  · have hm29 : m < 29 := by nlinarith
    exact hsmall m hm2 hm29 ⟨k, hk⟩
  · have hk29 : k < 29 := by nlinarith
    exact hsmall k hk2 hk29 ⟨m, by rw [hk, mul_comm]⟩

theorem OMA.solution : OMA.R_oeis_a248568_R2_H1_R1_H2_R1.H1 := by
  intro m hlo hhi hodd _ _ _ hno
  obtain ⟨t, rfl⟩ := hodd
  have hjlt : t - 151 < 150 := by omega
  have hcheck : checkOdd (t - 151) = true :=
    List.all_eq_true.mp checkOdd_all (t - 151) (List.mem_range.mpr hjlt)
  simp only [checkOdd, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨p, hp_mem, ⟨⟨⟨hplt, hqlo⟩, hqhi⟩, hqdiv⟩⟩ := hcheck
  have htarget : 2 * (t - 151) + 304 = 2 * t + 2 := by omega
  rw [htarget] at hplt hqlo hqhi hqdiv
  have hp : p.Prime := smallPrimes_prime p hp_mem
  have hq : (2 * t + 2 - p).Prime := prime_of_no_small_div _ hqlo hqhi hqdiv
  exact absurd
    ⟨p, 2 * t + 2 - p, 1, hp, hq, by omega, by omega,
      by simp only [Nat.primeFactors_one, Finset.empty_subset]⟩
    hno
