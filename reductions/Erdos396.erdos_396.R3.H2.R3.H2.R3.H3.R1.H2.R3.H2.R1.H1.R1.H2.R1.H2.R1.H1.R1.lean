import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R3_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (301, 602] at k = 451.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 301 < k → k ≤ 451 → ∃ C : ℕ, 2 ≤ C ∧
    ∀ B₀ : ℕ, ∃ B ≥ max B₀ (k + 1), ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ S : Finset ℕ,
      S ⊆ range T ∧ T < C * S.card ∧
      ∀ u ∈ S,
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, p ∣ n - i → ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)

def H2 : Prop :=
  ∀ k : ℕ, 451 < k → k ≤ 602 → ∃ C : ℕ, 2 ≤ C ∧
    ∀ B₀ : ℕ, ∃ B ≥ max B₀ (k + 1), ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ S : Finset ℕ,
      S ⊆ range T ∧ T < C * S.card ∧
      ∀ u ∈ S,
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, p ∣ n - i → ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R3_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 451
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
