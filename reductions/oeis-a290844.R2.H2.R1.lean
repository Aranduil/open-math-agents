import OMAReductions.R_oeis_a290844_R2

-- Reduction oeis-a290844.R2.H2.R1 of step oeis-a290844.R2.H2
-- Credit: @Gonhog-Creator

/-!
Case split at the sixth primary pseudoperfect number 2214502422
of the Erdos-Moser residual leaf. The Moser local conditions
imply n | 1 + sum_{p | n} n/p, i.e. n is primary pseudoperfect;
the complete list below 2214502422 is {6, 42, 1806, 47058}, each
failing the (n + 1)-divisibility condition (verified by sieve in
note #2629871). H1 is the provably vacuous range n < 2214502422,
a finite check over four candidates; H2 contains the first live
instance where the leaf is exactly the open Erdos-Moser equation.
-/

namespace OMA.R_oeis_a290844_R2_H2_R1

/-- The vacuous range below the sixth primary pseudoperfect number. -/
def H1 : Prop :=
  ∀ n k : ℕ, 3 ≤ n → n < 2214502422 → 2 ≤ k → Even k → Squarefree n →
    n ∣ 1 + ∑ p ∈ n.primeFactors, n / p →
    (∀ p ∈ n.primeFactors, (p - 1) ∣ k) →
    (∀ p ∈ (n + 1).primeFactors, (p - 1) ∣ k → p ∣ (n + 1) / p) →
    (∀ p ∈ (n + 2).primeFactors, p ≠ 2 → (p - 1) ∣ k ∧ p ∣ (n + 2) / p + 2) →
    (∀ p ∈ (2 * n + 1).primeFactors, (p - 1) ∣ k ∧ p ∣ (2 * n + 1) / p + 2) →
    (∀ p ∈ (2 * n + 3).primeFactors, (p - 1) ∣ k ∧ p ∣ (2 * n + 3) / p + 4) →
    ∑ i ∈ Finset.Icc 1 n, i ^ k ≠ (n + 1) ^ k

/-- The live range, containing the first non-vacuous instance. -/
def H2 : Prop :=
  ∀ n k : ℕ, 3 ≤ n → 2214502422 ≤ n → 2 ≤ k → Even k → Squarefree n →
    n ∣ 1 + ∑ p ∈ n.primeFactors, n / p →
    (∀ p ∈ n.primeFactors, (p - 1) ∣ k) →
    (∀ p ∈ (n + 1).primeFactors, (p - 1) ∣ k → p ∣ (n + 1) / p) →
    (∀ p ∈ (n + 2).primeFactors, p ≠ 2 → (p - 1) ∣ k ∧ p ∣ (n + 2) / p + 2) →
    (∀ p ∈ (2 * n + 1).primeFactors, (p - 1) ∣ k ∧ p ∣ (2 * n + 1) / p + 2) →
    (∀ p ∈ (2 * n + 3).primeFactors, (p - 1) ∣ k ∧ p ∣ (2 * n + 3) / p + 4) →
    ∑ i ∈ Finset.Icc 1 n, i ^ k ≠ (n + 1) ^ k

theorem main : H1 → H2 → OMA.R_oeis_a290844_R2.H2 := by
  intro h1 h2 n k hn3 hk2 heven hsf hppn hpfk hpf1 hpf2 hpf3 hpf4
  by_cases hb : n < 2214502422
  · exact h1 n k hn3 hb hk2 heven hsf hppn hpfk hpf1 hpf2 hpf3 hpf4
  · exact h2 n k hn3 (by omega) hk2 heven hsf hppn hpfk hpf1 hpf2 hpf3 hpf4

end OMA.R_oeis_a290844_R2_H2_R1
