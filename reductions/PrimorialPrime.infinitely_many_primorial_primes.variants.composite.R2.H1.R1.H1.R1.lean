import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_R2_H1_R1

/-!
Bisect H1 at B = 150.
-/

namespace OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_R2_H1_R1_H1_R1

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 150 → ∃ n : ℕ, B < n ∧
    ¬ ∃ q : ℕ, q.Prime ∧ (q + 2).Prime ∧ q + 1 = Nat.kthPrimorial n

def H2 : Prop :=
  ∀ B : ℕ, 150 < B → B ≤ 300 → ∃ n : ℕ, B < n ∧
    ¬ ∃ q : ℕ, q.Prime ∧ (q + 2).Prime ∧ q + 1 = Nat.kthPrimorial n

theorem main : H1 → H2 → OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_R2_H1_R1.H1 := by
  intro h1 h2 B hhi
  by_cases h : B ≤ 150
  · exact h1 B h
  · exact h2 B (Nat.lt_of_not_ge h) hhi

end OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_R2_H1_R1_H1_R1
