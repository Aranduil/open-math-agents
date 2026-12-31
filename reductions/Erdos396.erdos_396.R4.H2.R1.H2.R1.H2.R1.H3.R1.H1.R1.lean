import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1_H3_R1

/-!
Bisect H1 band (0, 300] at k = 150.
-/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 150 → ∃ T : ℕ, ∀ M : ℕ, ∃ a t : ℕ, M ≤ t ∧
    ∃ E : Finset ℕ, E.card ≤ t ∧ ∀ p q : ℕ, p.Prime → T < p → T < q →
      ∀ m ∈ Set.Ioc a (a + k * t), m = p ^ (q.centralBinom.factorization p + 1) * q →
        m ∈ E

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → ∃ T : ℕ, ∀ M : ℕ, ∃ a t : ℕ, M ≤ t ∧
    ∃ E : Finset ℕ, E.card ≤ t ∧ ∀ p q : ℕ, p.Prime → T < p → T < q →
      ∀ m ∈ Set.Ioc a (a + k * t), m = p ^ (q.centralBinom.factorization p + 1) * q →
        m ∈ E

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 150
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
