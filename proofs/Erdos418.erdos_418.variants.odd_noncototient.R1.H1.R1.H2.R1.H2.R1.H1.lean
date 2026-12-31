import OMAReductions.R_Erdos418_erdos_418_variants_odd_noncototient_R1_H1_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Credit: @rickmanelius for cototient_two_primes in R1.
-- Source: reductions/Erdos418.erdos_418.variants.odd_noncototient.R1.lean
-- Source: Prime complement method in proofs/Erdos418.erdos_418.variants.odd_noncototient.R1.H1.R1.H2.R1.H1.lean

open OMA.R_Erdos418_erdos_418_variants_odd_noncototient_R1

private theorem prime_of_sieve {r : ℕ} (lo : 2 ≤ r) (hi : r ≤ 1200)
    (h : Nat.Coprime r (Nat.factorial 34)) : r.Prime := by
  by_contra bad
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < r) bad
  have small : r.minFac ≤ 34 := by
    by_contra! hlarge
    have := Nat.pow_le_pow_left (show 35 ≤ r.minFac by omega) 2
    omega
  have hp := Nat.minFac_prime (by omega : r ≠ 1)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd r) (hp.dvd_factorial.mpr small)
  rw [Nat.coprime_iff_gcd_eq_one.mp h] at hd
  exact hp.ne_one (Nat.eq_one_of_dvd_one hd)

/- Nine first summands suffice for all 300 odd numbers in this interval.
   The construction uses neither the special form of k+1 nor the exclusions. -/
private theorem oddWindow (k : ℕ) (lo : 600 < k) (hi : k ≤ 1200) (odd : Odd k) :
    ∃ n : ℕ, n - n.totient = k := by
  let qs : List ℕ := [257, 109, 3, 181, 41, 73, 149, 7, 17]
  have primes : qs.all (fun q => decide (Nat.Prime q ∧ q < 300)) = true := by
    decide +kernel
  have cover : ∀ i : Fin 300,
      qs.any (fun q =>
        decide (Nat.Coprime (2 * i.val + 602 - q) (Nat.factorial 34))) = true := by
    decide +kernel
  obtain ⟨j, hj⟩ := odd
  have row := cover ⟨j - 300, by omega⟩
  dsimp only at row
  rw [show 2 * (j - 300) + 602 = k + 1 by omega] at row
  obtain ⟨q, hmem, good⟩ := List.any_eq_true.mp row
  obtain ⟨hq, hlt⟩ := of_decide_eq_true (List.all_eq_true.mp primes q hmem)
  have hr := prime_of_sieve (r := k + 1 - q) (by omega) (by omega) (of_decide_eq_true good)
  refine ⟨q * (k + 1 - q), ?_⟩
  rw [cototient_two_primes hq hr (by omega)]
  omega

theorem OMA.solution : OMA.R_Erdos418_erdos_418_variants_odd_noncototient_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k _ lo hi odd _ _ _ _ _ _
  exact oddWindow k lo hi odd
