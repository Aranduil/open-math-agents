import OMAReductions.R_mo_510780_R1_H4_R1

/-!
Bisect H1 band (0, 300] at n = 150.
-/

namespace OMA.R_mo_510780_R1_H4_R1_H1_R1

open scoped BigOperators
open OMA.S_mo_510780 (sumFour dyadicSum additiveCharacter)

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 150 → Odd n →
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ C : ℕ, 1 ≤ C →
      ‖∑ c ∈ (Finset.Ico C (2 * C)).filter (fun c => ¬ 4 ∣ c),
        if hc : c = 0 then 0 else @sumFour n c ⟨hc⟩‖ ≤ K * (C : ℝ) ^ (2 - ε)

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → Odd n →
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ C : ℕ, 1 ≤ C →
      ‖∑ c ∈ (Finset.Ico C (2 * C)).filter (fun c => ¬ 4 ∣ c),
        if hc : c = 0 then 0 else @sumFour n c ⟨hc⟩‖ ≤ K * (C : ℝ) ^ (2 - ε)

theorem main : H1 → H2 → OMA.R_mo_510780_R1_H4_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 150
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_510780_R1_H4_R1_H1_R1
