import OMAReductions.R_wpc_morton_silverman_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
Bisect H1 at d = 75.
-/

namespace OMA.R_wpc_morton_silverman_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

open OMA.S_wpc_morton_silverman
open Polynomial

def H1 : Prop :=
  ∀ d D : ℕ, d ≤ 75 → 2 ≤ d → 2 ≤ D → ∃ L : ℕ,
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = D →
      ∀ p q : K[X], IsCoprime p q → max p.natDegree q.natDegree = d → q.natDegree = 0 →
        ∀ a : K, IsPreperiodic (act p q) (some a) →
          ∃ k : ℕ, 0 < k ∧ (act p q)^[k] ((act p q)^[L] (some a)) = (act p q)^[L] (some a)

def H2 : Prop :=
  ∀ d D : ℕ, 75 < d → d ≤ 150 → 2 ≤ d → 2 ≤ D → ∃ L : ℕ,
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = D →
      ∀ p q : K[X], IsCoprime p q → max p.natDegree q.natDegree = d → q.natDegree = 0 →
        ∀ a : K, IsPreperiodic (act p q) (some a) →
          ∃ k : ℕ, 0 < k ∧ (act p q)^[k] ((act p q)^[L] (some a)) = (act p q)^[L] (some a)

theorem main : H1 → H2 → OMA.R_wpc_morton_silverman_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 d D hhi
  by_cases h : d ≤ 75
  · exact h1 d D h
  · exact h2 d D (Nat.lt_of_not_ge h) hhi

end OMA.R_wpc_morton_silverman_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
