import OMAReductions.R_Erdos418_erdos_418_variants_odd_noncototient_R1_H1_R1_H2_R1

-- Credit: @rickmanelius for cototient_two_primes in R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dbd8e0449a358a77b035f2aaa5524212af84fbb2/reductions/Erdos418.erdos_418.variants.odd_noncototient.R1.lean
-- Credit: @walterreade for the split at 600.
-- Source: https://lefttosolve.com/r/156450

open OMA.R_Erdos418_erdos_418_variants_odd_noncototient_R1

/-- For every p in [151, 300], one of ten small primes complements 2p to a prime.
The proof works without the primality and family exclusions in H1. -/
private theorem oddInterval (k p : ℕ) (lo : 300 < k) (hi : k ≤ 600) (hp : k + 1 = 2 * p) :
    ∃ n : ℕ, n - n.totient = k := by
  have cert : ((List.range 150).all fun i =>
      [3, 5, 7, 11, 13, 17, 19, 29, 31, 47].any fun q =>
        decide (Nat.Prime q ∧ q < 100 ∧ Nat.Prime (2 * (i + 151) - q))) = true := by
    decide +kernel
  have row := List.all_eq_true.1 cert (p - 151) (List.mem_range.2 (by omega))
  rw [show p - 151 + 151 = p by omega] at row
  obtain ⟨q, _, hq⟩ := List.any_eq_true.1 row
  obtain ⟨hq, hsmall, hr⟩ := of_decide_eq_true hq
  refine ⟨q * (2 * p - q), ?_⟩
  rw [cototient_two_primes hq hr (by omega)]
  omega

theorem OMA.solution : OMA.R_Erdos418_erdos_418_variants_odd_noncototient_R1_H1_R1_H2_R1.H1 := by
  intro k p lo hi _ _ _ hp _ _ _
  exact oddInterval k p lo hi hp
