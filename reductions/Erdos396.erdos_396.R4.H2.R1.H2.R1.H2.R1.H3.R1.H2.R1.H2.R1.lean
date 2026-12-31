import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-!
Refine H2 at k = 1200.
-/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 600 < k → k ≤ 1200 → ∃ T : ℕ, ∀ M : ℕ, ∃ a t : ℕ, M ≤ t ∧
    ∃ E : Finset ℕ, E.card ≤ t ∧ ∀ p q : ℕ, p.Prime → T < p → T < q →
      ∀ m ∈ Set.Ioc a (a + k * t), m = p ^ (q.centralBinom.factorization p + 1) * q →
        m ∈ E

def H2 : Prop :=
  ∀ k : ℕ, 1200 < k → ∃ T : ℕ, ∀ M : ℕ, ∃ a t : ℕ, M ≤ t ∧
    ∃ E : Finset ℕ, E.card ≤ t ∧ ∀ p q : ℕ, p.Prime → T < p → T < q →
      ∀ m ∈ Set.Ioc a (a + k * t), m = p ^ (q.centralBinom.factorization p + 1) * q →
        m ∈ E

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1200
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
