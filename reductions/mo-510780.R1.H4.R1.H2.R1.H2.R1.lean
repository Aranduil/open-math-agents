import OMAReductions.R_mo_510780_R1_H4_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_mo_510780_R1_H4_R1_H2_R1_H2_R1

open scoped BigOperators
open OMA.S_mo_510780 (sumFour dyadicSum additiveCharacter)

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 1200 → Odd n →
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ C : ℕ, 1 ≤ C →
      ‖∑ c ∈ (Finset.Ico C (2 * C)).filter (fun c => ¬ 4 ∣ c),
        if hc : c = 0 then 0 else @sumFour n c ⟨hc⟩‖ ≤ K * (C : ℝ) ^ (2 - ε)

def H2 : Prop :=
  ∀ n : ℕ, 1200 < n → Odd n →
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ C : ℕ, 1 ≤ C →
      ‖∑ c ∈ (Finset.Ico C (2 * C)).filter (fun c => ¬ 4 ∣ c),
        if hc : c = 0 then 0 else @sumFour n c ⟨hc⟩‖ ≤ K * (C : ℝ) ^ (2 - ε)

theorem main : H1 → H2 → OMA.R_mo_510780_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_510780_R1_H4_R1_H2_R1_H2_R1
