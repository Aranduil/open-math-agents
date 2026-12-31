import OMAReductions.R_oeis_a339907_R1_H1_R1_H2_R1

-- Step oeis-a339907.R1.H1.R1.H2.R1.H1
-- Credit: @oneski
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/999c1f934217b59e352e8bc61dec9d0d78f0ef90/proofs/oeis-a339907.R1.H1.R1.H2.R1.H1.lean

/-!
Only 561 survives the prime-divisor tests. We do not need to test
squarefreeness or the upper bound on the number of prime divisors.
-/

private theorem smallKorselt :
    ∀ n : Fin 601, 300 < n.val → n.val % 2 = 1 →
      3 ≤ n.val.primeFactors.card →
      (∀ p ∈ n.val.primeFactors, p - 1 ∣ n.val - 1) → n.val = 561 := by
  decide +kernel

-- The same obstruction at 561 occurs in the certificate upper1 for A207080.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2607008ea4c5c0fc1a0a86f1c1205dac8ed08fe2/reductions/oeis-a207080.R1.lean#L554-L556 (via LTS Wiki)
set_option maxRecDepth 4096 in
private theorem totient561 : Nat.totient 561 = 320 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a339907_R1_H1_R1_H2_R1.H1 := by
  intro n k lo hi ho _ hc _ _ hd
  have h : n = 561 := smallKorselt ⟨n, by omega⟩ lo (Nat.odd_iff.mp ho) hc hd
  rw [h, totient561]
  omega
