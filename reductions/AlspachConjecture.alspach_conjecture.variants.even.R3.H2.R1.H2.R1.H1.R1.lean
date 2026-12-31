import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R3_H2_R1_H2_R1

/-!
Bisect H1 at q = 150.
-/

namespace OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R3_H2_R1_H2_R1_H1_R1

open SimpleGraph AlspachConjecture

def H1 : Prop :=
  ∀ q : ℕ, q ≤ 150 → ∀ (m : Multiset ℕ),
    100 < q →
    (∀ k ∈ m, 3 ≤ k ∧ k + 2 ≤ 2 * q) → m.sum + 2 * q = 2 * q * q →
    m.count 4 < q - 1 →
      ∃ C : Multiset (Cycle ((completeGraph (Fin q)).comap (Prod.fst (β := Bool)))),
        IsCycleDecomposition _ C ∧ lengths C = m

def H2 : Prop :=
  ∀ q : ℕ, 150 < q → q ≤ 300 → ∀ (m : Multiset ℕ),
    100 < q →
    (∀ k ∈ m, 3 ≤ k ∧ k + 2 ≤ 2 * q) → m.sum + 2 * q = 2 * q * q →
    m.count 4 < q - 1 →
      ∃ C : Multiset (Cycle ((completeGraph (Fin q)).comap (Prod.fst (β := Bool)))),
        IsCycleDecomposition _ C ∧ lengths C = m

theorem main : H1 → H2 → OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 q hhi
  by_cases h : q ≤ 150
  · exact h1 q h
  · exact h2 q (Nat.lt_of_not_ge h) hhi

end OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R3_H2_R1_H2_R1_H1_R1
