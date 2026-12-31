import OMAReductions.R_oeis_a067603_R1

namespace OMA.R_oeis_a067603_R1_H2_R1

open OMA.S_oeis_a067603 OMA.R_oeis_a067603_R1

/-- The first skipped case has gap `4n` and an odd left multiplier. -/
def H1 : Prop := ∀ n k u : ℕ, 20 < n → 1 ≤ k → Odd u →
  nthPrime k + 1 = (2 * n) * u → nthPrime (k + 1) = nthPrime k + 4 * n →
  ∃ j : ℕ, 1 ≤ j ∧ j < k ∧
    (nthPrime (j + 1) - nthPrime j = 2 * n ∧ 2 * n ∣ nthPrime j + 1)

/-- Gaps that skip at least two intermediate multiples. -/
def H2 : Prop := ∀ n k u v : ℕ, 20 < n → 1 ≤ k → 0 < u → 3 ≤ v →
  u.Coprime v → nthPrime k + 1 = (2 * n) * u →
  nthPrime (k + 1) = nthPrime k + (2 * n) * v →
  ∃ j : ℕ, 1 ≤ j ∧ j < k ∧
    (nthPrime (j + 1) - nthPrime j = 2 * n ∧ 2 * n ∣ nthPrime j + 1)

-- The multiplier table is obtained from the aligned gaps at the indices in the A067603 b-file.
-- The checker verifies the endpoint primes, every intervening odd candidate, and every earlier
-- shifted multiple. An earlier shifted multiple is either composite or has a prime less than
-- 4n ahead, which rules out all skips of at least two multiples at once.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma certificate (n : ℕ) (hn : 11 ≤ n) (hN : n ≤ 20) :
    ∃ m : ℕ, 0 < m ∧
      let p := 2 * n * m - 1
      p.Prime ∧ (p + 2 * n).Prime ∧
      (∀ i < n - 1, ¬ (p + 2 * (i + 1)).Prime) ∧
      (∀ u < m, (2 * n * u - 1).Prime →
        ∃ i < 2 * n - 1, (2 * n * u - 1 + 2 * (i + 1)).Prime) := by
  let trial : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
    59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139,
    149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
    239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]
  -- The primorial lets the kernel test all trial divisors with a single gcd.
  let modulus : ℕ :=
    2043779758005154482257388030892804056228591188672553240869361360495290305558100337270153956915591354354320728837959427210
  have modulus_prod : modulus = trial.prod := by decide +kernel
  have modulus_dvd : modulus ∣ (299 : ℕ).factorial := by decide +kernel
  let test (r : ℕ) : Bool := if r < 300 then decide (r ∈ trial) else r.gcd modulus == 1
  have trial_prime : ∀ d ∈ trial, d.Prime := by decide +kernel
  have trial_mem : ∀ d : Fin 300, d.val.Prime → d.val ∈ trial := by decide +kernel
  have test_spec {r : ℕ} (hr : r < 300 ^ 2) : test r = true ↔ r.Prime := by
    by_cases hr300 : r < 300
    · simp only [test, if_pos hr300, decide_eq_true_eq]
      exact ⟨trial_prime r, trial_mem ⟨r, hr300⟩⟩
    · simp only [test, if_neg hr300, beq_iff_eq]
      constructor
      · intro hg
        by_contra hnp
        have hsq := Nat.minFac_sq_le_self (show 0 < r by omega) hnp
        have hlt : r.minFac < 300 := by
          by_contra! hge
          have hm := Nat.mul_le_mul hge hge
          rw [pow_two] at hsq hr
          omega
        have hd := Nat.minFac_prime (show r ≠ 1 by omega)
        have hf : r.minFac ∣ modulus := by
          rw [modulus_prod]
          exact List.dvd_prod (trial_mem ⟨r.minFac, hlt⟩ hd)
        have hdiv := Nat.dvd_gcd (Nat.minFac_dvd r) hf
        rw [hg] at hdiv
        exact hd.ne_one (Nat.dvd_one.mp hdiv)
      · intro hp
        apply (hp.coprime_iff_not_dvd).mpr
        intro hd
        have := hp.dvd_factorial.mp (hd.trans modulus_dvd)
        omega
  have rows : ∃ m : ℕ, 0 < m ∧ 2 * n * m + 4 * n < 300 ^ 2 ∧
      let p := 2 * n * m - 1
      test p = true ∧ test (p + 2 * n) = true ∧
      (List.range (n - 1)).all (fun i => !test (p + 2 * (i + 1))) = true ∧
      (List.range m).all (fun u =>
        let r := 2 * n * u - 1
        !test r || (List.range (2 * n - 1)).any (fun i => test (r + 2 * (i + 1)))) = true := by
    interval_cases n
    · refine ⟨170, ?_⟩; decide +kernel
    · refine ⟨295, ?_⟩; decide +kernel
    · refine ⟨462, ?_⟩; decide +kernel
    · refine ⟨1880, ?_⟩; decide +kernel
    · refine ⟨629, ?_⟩; decide +kernel
    · refine ⟨2070, ?_⟩; decide +kernel
    · refine ⟨2276, ?_⟩; decide +kernel
    · refine ⟨754, ?_⟩; decide +kernel
    · refine ⟨1344, ?_⟩; decide +kernel
    · refine ⟨1901, ?_⟩; decide +kernel
  obtain ⟨m, hm, hb, hp, hq, hgap, hearlier⟩ := rows
  refine ⟨m, hm, (test_spec (by omega)).mp hp, (test_spec (by omega)).mp hq, ?_, ?_⟩
  · intro i hi hip
    have hf := (List.all_eq_true.mp hgap) i (List.mem_range.mpr hi)
    have ht := (test_spec (by omega)).mpr hip
    simp [ht] at hf
  · intro u hu hpu
    have hmul := Nat.mul_le_mul_left (2 * n) hu.le
    have hex := (List.all_eq_true.mp hearlier) u (List.mem_range.mpr hu)
    have ht := (test_spec (by omega)).mpr hpu
    simp only [ht, Bool.not_true, Bool.false_or] at hex
    obtain ⟨i, hi, hip⟩ := List.any_eq_true.mp hex
    have hil := List.mem_range.mp hi
    exact ⟨i, hil, (test_spec (by omega)).mp hip⟩

lemma aligned_index {n p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hq : (p + 2 * n).Prime)
    (hn : 0 < n) (h : ∀ i < n - 1, ¬ (p + 2 * (i + 1)).Prime) :
    ∃ j : ℕ, 1 ≤ j ∧ nthPrime j = p ∧ nthPrime (j + 1) = p + 2 * n := by
  let j := Nat.count Nat.Prime p + 1
  have hj : 1 ≤ j := by dsimp [j]; omega
  have hjp : nthPrime j = p := by
    simpa [nthPrime, j] using Nat.nth_count hp
  have hnext : p < nthPrime (j + 1) := by simpa only [hjp] using nthPrime_lt_next hj
  have hle : nthPrime (j + 1) ≤ p + 2 * n := by
    by_contra! hlt
    exact not_prime_between hj (by omega) hlt hq
  refine ⟨j, hj, hjp, le_antisymm hle (le_of_not_gt ?_)⟩
  intro hlt
  have hprime : (nthPrime (j + 1)).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hpOdd := (hp.eq_two_or_odd.resolve_left (by omega))
  have hnextOdd := (hprime.eq_two_or_odd.resolve_left (by omega))
  let i := (nthPrime (j + 1) - p) / 2 - 1
  have hi : i < n - 1 := by dsimp [i]; omega
  have heq : nthPrime (j + 1) = p + 2 * (i + 1) := by dsimp [i]; omega
  exact h i hi (heq ▸ hprime)

lemma certified_range (n k u v : ℕ) (hn : 11 ≤ n) (hN : n ≤ 20)
    (hk : 1 ≤ k) (hv : 2 ≤ v)
    (hp : nthPrime k + 1 = (2 * n) * u)
    (hq : nthPrime (k + 1) = nthPrime k + (2 * n) * v) :
    ∃ j : ℕ, 1 ≤ j ∧ j < k ∧
      (nthPrime (j + 1) - nthPrime j = 2 * n ∧ 2 * n ∣ nthPrime j + 1) := by
  obtain ⟨m, hm, hp0, hq0, hgap, hearlier⟩ := certificate n hn hN
  let p := 2 * n * m - 1
  change p.Prime at hp0
  change (p + 2 * n).Prime at hq0
  have hm_le : 2 * n ≤ 2 * n * m := by
    simpa using Nat.mul_le_mul_left (2 * n) hm
  have hp2 : 2 < p := by dsimp [p]; omega
  obtain ⟨j, hj, hjp, hjq⟩ := aligned_index hp0 hp2 hq0 (by omega) hgap
  have hskip : nthPrime k + 4 * n ≤ nthPrime (k + 1) := by
    have hh := Nat.mul_le_mul_left (2 * n) hv
    rw [hq]
    omega
  have hkp : p < nthPrime k := by
    by_contra! hle
    have hum : u ≤ m := by
      refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2 * n by omega)
      dsimp [p] at hle
      omega
    rcases lt_or_eq_of_le hum with hu_lt | rfl
    · have hprime : (nthPrime k).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
      have hr : 2 * n * u - 1 = nthPrime k := by omega
      obtain ⟨i, hi, hip⟩ := hearlier u hu_lt (hr.symm ▸ hprime)
      rw [hr] at hip
      exact not_prime_between hk (by omega) (by omega) hip
    · have heq : nthPrime k = p := by dsimp [p]; omega
      exact not_prime_between hk (by omega) (by omega) hq0
  have hjk : j < k := by
    have hlt : nthPrime j < nthPrime k := by simpa only [hjp]
    unfold nthPrime at hlt
    have hidx := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp hlt
    omega
  refine ⟨j, hj, hjk, by omega, m, ?_⟩
  dsimp [p] at hjp
  omega

lemma intermediate_nonprime {n k v : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (hq : nthPrime (k + 1) = nthPrime k + (2 * n) * v) :
    ∀ t : ℕ, 0 < t → t < v → ¬ (nthPrime k + (2 * n) * t).Prime := by
  intro t ht htv
  apply not_prime_between hk
  · exact Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) ht)
  · rw [hq]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left htv (by omega)) _

theorem necessary (h : OMA.R_oeis_a067603_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro n k u hn hk hu hp hq
    have hq' : nthPrime (k + 1) = nthPrime k + (2 * n) * 2 := by omega
    have hu' : 0 < u := by obtain ⟨a, ha⟩ := hu; omega
    exact h n k u 2 (by omega) hk hu' le_rfl (Nat.coprime_two_right.mpr hu) hp hq'
      (intermediate_nonprime (by omega) hk hq')
  · intro n k u v hn hk hu hv hc hp hq
    exact h n k u v (by omega) hk hu (by omega) hc hp hq
      (intermediate_nonprime (by omega) hk hq)

theorem main : H1 → H2 → OMA.R_oeis_a067603_R1.H2 := by
  intro double longer n k u v hn hk hu hv hc hp hq _
  by_cases hN : n ≤ 20
  · exact certified_range n k u v hn hN hk hv hp hq
  · by_cases hv2 : v = 2
    · subst v
      exact double n k u (by omega) hk (Nat.coprime_two_right.mp hc) hp (by omega)
    · exact longer n k u v (by omega) hk hu (by omega) hc hp hq

end OMA.R_oeis_a067603_R1_H2_R1
