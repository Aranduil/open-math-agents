import OMAReductions.R_arxiv_2604_17847_R1_H1_R2_H2_R1_H2_R1

/-!
Refine H2 at primeMod = 1200.
-/

namespace OMA.R_arxiv_2604_17847_R1_H1_R2_H2_R1_H2_R1_H2_R1

open OMA.S_arxiv_2604_17847
open OMA.R_arxiv_2604_17847_R1 (finite_prime_cover_iff fixed_rank_family totient_fib_witness)

def H1 : Prop :=
  ∀ primeMod half probe : ℕ, 600 < primeMod → primeMod ≤ 1200 → primeMod.Prime → 61 < primeMod →
    ¬ primeMod ∣ (Nat.fib (pisano primeMod)).totient →
    0 < half → 2 * half < pisano primeMod → primeMod ∣ (Nat.fib (2 * half)).totient →
    0 < probe → probe ≡ half [MOD pisano primeMod] → ¬ primeMod ∣ (Nat.fib probe).totient →
    primeMod ∣ (2 * Nat.fib (probe + 1) - Nat.fib probe).totient →
    ∃ index : ℕ, 0 < index ∧ 2 * index ≡ 2 * half [MOD pisano primeMod] ∧
      ¬ primeMod ∣ (Nat.fib index).totient ∧
      ¬ primeMod ∣ (2 * Nat.fib (index + 1) - Nat.fib index).totient

def H2 : Prop :=
  ∀ primeMod half probe : ℕ, 1200 < primeMod → primeMod.Prime → 61 < primeMod →
    ¬ primeMod ∣ (Nat.fib (pisano primeMod)).totient →
    0 < half → 2 * half < pisano primeMod → primeMod ∣ (Nat.fib (2 * half)).totient →
    0 < probe → probe ≡ half [MOD pisano primeMod] → ¬ primeMod ∣ (Nat.fib probe).totient →
    primeMod ∣ (2 * Nat.fib (probe + 1) - Nat.fib probe).totient →
    ∃ index : ℕ, 0 < index ∧ 2 * index ≡ 2 * half [MOD pisano primeMod] ∧
      ¬ primeMod ∣ (Nat.fib index).totient ∧
      ¬ primeMod ∣ (2 * Nat.fib (index + 1) - Nat.fib index).totient

theorem main : H1 → H2 → OMA.R_arxiv_2604_17847_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 primeMod half probe hlo
  by_cases h : primeMod ≤ 1200
  · exact h1 primeMod half probe hlo h
  · exact h2 primeMod half probe (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2604_17847_R1_H1_R2_H2_R1_H2_R1_H2_R1
