import OMAReductions.R_Erdos393_erdos_393_R1_H2_R2_H2_R1_H1_R1

/-!
Refine H2 at d = 20.
-/

namespace OMA.R_Erdos393_erdos_393_R1_H2_R2_H2_R1_H1_R1_H2_R1

open Finset
open scoped Nat

def H1 : Prop :=
  ∀ d : ℕ, 10 < d → d ≤ 20 → d ≤ 20 → ∃ k : ℕ, ∀ x : ℕ, 0 < x → x + d ≤ (∏ p ∈ x.primeFactors ∪ (x + d).primeFactors, p) ^ k

def H2 : Prop :=
  ∀ d : ℕ, 20 < d → d ≤ 20 → ∃ k : ℕ, ∀ x : ℕ, 0 < x → x + d ≤ (∏ p ∈ x.primeFactors ∪ (x + d).primeFactors, p) ^ k

theorem main : H1 → H2 → OMA.R_Erdos393_erdos_393_R1_H2_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 d hlo
  by_cases h : d ≤ 20
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_Erdos393_erdos_393_R1_H2_R2_H2_R1_H1_R1_H2_R1
