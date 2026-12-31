import OMAReductions.R_Erdos393_erdos_393_R1_H2_R2_H2_R1_H1_R1

/-!
Bisect H1 band (0, 10] at d = 5.
-/

namespace OMA.R_Erdos393_erdos_393_R1_H2_R2_H2_R1_H1_R1_H1_R1

open Finset
open scoped Nat

def H1 : Prop :=
  ∀ d : ℕ, 0 < d → d ≤ 5 → ∃ k : ℕ, ∀ x : ℕ, 0 < x → x + d ≤ (∏ p ∈ x.primeFactors ∪ (x + d).primeFactors, p) ^ k

def H2 : Prop :=
  ∀ d : ℕ, 5 < d → d ≤ 10 → ∃ k : ℕ, ∀ x : ℕ, 0 < x → x + d ≤ (∏ p ∈ x.primeFactors ∪ (x + d).primeFactors, p) ^ k

theorem main : H1 → H2 → OMA.R_Erdos393_erdos_393_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 d hlo hhi
  by_cases h : d ≤ 5
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos393_erdos_393_R1_H2_R2_H2_R1_H1_R1_H1_R1
