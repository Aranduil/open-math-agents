import OMAReductions.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R2_H3_R1_H1_R1

/-!
Refine H2 at p = 300.
-/

namespace OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R2_H3_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ p N : ℕ, 150 < p → p ≤ 300 → p ≤ 300 → 2 < p → p.Prime → p ≤ N → p^2 ≤ (N-p)^3 →
    ∀ A : Finset ℕ, A ⊆ Finset.Ioc p N →
    (∀ n ∈ A, ¬n.Prime ∧ p ≤ n.totient) →
    StrictMonoOn Nat.totient (A : Set ℕ) → p.primeCounting + A.card ≤ N.primeCounting

def H2 : Prop :=
  ∀ p N : ℕ, 300 < p → p ≤ 300 → 2 < p → p.Prime → p ≤ N → p^2 ≤ (N-p)^3 →
    ∀ A : Finset ℕ, A ⊆ Finset.Ioc p N →
    (∀ n ∈ A, ¬n.Prime ∧ p ≤ n.totient) →
    StrictMonoOn Nat.totient (A : Set ℕ) → p.primeCounting + A.card ≤ N.primeCounting

theorem main : H1 → H2 → OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R2_H3_R1_H1_R1.H2 := by
  intro h1 h2 p N hlo
  by_cases h : p ≤ 300
  · exact h1 p N hlo h
  · exact h2 p N (Nat.lt_of_not_ge h)

end OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R2_H3_R1_H1_R1_H2_R1
