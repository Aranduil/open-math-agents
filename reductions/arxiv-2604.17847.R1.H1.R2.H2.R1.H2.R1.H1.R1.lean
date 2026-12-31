import OMAReductions.R_arxiv_2604_17847_R1_H1_R2_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at primeMod = 450.
-/

namespace OMA.R_arxiv_2604_17847_R1_H1_R2_H2_R1_H2_R1_H1_R1

open OMA.S_arxiv_2604_17847
open OMA.R_arxiv_2604_17847_R1 (finite_prime_cover_iff fixed_rank_family totient_fib_witness)

def H1 : Prop :=
  ∀ primeMod half probe : ℕ, 300 < primeMod → primeMod ≤ 450 → primeMod.Prime → 61 < primeMod →
    ¬ primeMod ∣ (Nat.fib (pisano primeMod)).totient →
    0 < half → 2 * half < pisano primeMod → primeMod ∣ (Nat.fib (2 * half)).totient →
    0 < probe → probe ≡ half [MOD pisano primeMod] → ¬ primeMod ∣ (Nat.fib probe).totient →
    primeMod ∣ (2 * Nat.fib (probe + 1) - Nat.fib probe).totient →
    ∃ index : ℕ, 0 < index ∧ 2 * index ≡ 2 * half [MOD pisano primeMod] ∧
      ¬ primeMod ∣ (Nat.fib index).totient ∧
      ¬ primeMod ∣ (2 * Nat.fib (index + 1) - Nat.fib index).totient

def H2 : Prop :=
  ∀ primeMod half probe : ℕ, 450 < primeMod → primeMod ≤ 600 → primeMod.Prime → 61 < primeMod →
    ¬ primeMod ∣ (Nat.fib (pisano primeMod)).totient →
    0 < half → 2 * half < pisano primeMod → primeMod ∣ (Nat.fib (2 * half)).totient →
    0 < probe → probe ≡ half [MOD pisano primeMod] → ¬ primeMod ∣ (Nat.fib probe).totient →
    primeMod ∣ (2 * Nat.fib (probe + 1) - Nat.fib probe).totient →
    ∃ index : ℕ, 0 < index ∧ 2 * index ≡ 2 * half [MOD pisano primeMod] ∧
      ¬ primeMod ∣ (Nat.fib index).totient ∧
      ¬ primeMod ∣ (2 * Nat.fib (index + 1) - Nat.fib index).totient

theorem main : H1 → H2 → OMA.R_arxiv_2604_17847_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 primeMod half probe hlo hhi
  by_cases h : primeMod ≤ 450
  · exact h1 primeMod half probe hlo h
  · exact h2 primeMod half probe (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2604_17847_R1_H1_R2_H2_R1_H2_R1_H1_R1
