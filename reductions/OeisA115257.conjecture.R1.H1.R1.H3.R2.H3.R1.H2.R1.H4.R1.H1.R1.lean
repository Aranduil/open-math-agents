import OMAReductions.R_OeisA115257_conjecture_R1_H1_R1_H3_R2_H3_R1_H2_R1_H4_R1
import Mathlib

-- Reduction OeisA115257.conjecture.R1.H1.R1.H3.R2.H3.R1.H2.R1.H4.R1.H1.R1 of step OeisA115257.conjecture.R1.H1.R1.H3.R2.H3.R1.H2.R1.H4.R1.H1
-- Splits odd n in [449, 463] into 4 sub-ranges.

namespace OMA.R_OeisA115257_conjecture_R1_H1_R1_H3_R2_H3_R1_H2_R1_H4_R1_H1_R1

open Polynomial Finset

def H1 : Prop :=
  ∀ n d : ℕ, Odd n → 449 ≤ n → n ≤ 451 → Odd d → 3 ≤ d → d ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ p ≤ 10000 ∧
      ∀ F : (ZMod p)[X], F.Monic → F.natDegree = d →
      ¬ F ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom:ZMod p)^2) * X^i

def H2 : Prop :=
  ∀ n d : ℕ, Odd n → 453 ≤ n → n ≤ 455 → Odd d → 3 ≤ d → d ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ p ≤ 10000 ∧
      ∀ F : (ZMod p)[X], F.Monic → F.natDegree = d →
      ¬ F ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom:ZMod p)^2) * X^i

def H3 : Prop :=
  ∀ n d : ℕ, Odd n → 457 ≤ n → n ≤ 459 → Odd d → 3 ≤ d → d ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ p ≤ 10000 ∧
      ∀ F : (ZMod p)[X], F.Monic → F.natDegree = d →
      ¬ F ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom:ZMod p)^2) * X^i

def H4 : Prop :=
  ∀ n d : ℕ, Odd n → 461 ≤ n → n ≤ 463 → Odd d → 3 ≤ d → d ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ p ≤ 10000 ∧
      ∀ F : (ZMod p)[X], F.Monic → F.natDegree = d →
      ¬ F ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom:ZMod p)^2) * X^i

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA115257_conjecture_R1_H1_R1_H3_R2_H3_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 n d hodd hlo hhi hd hd3 hdle
  by_cases c1 : n ≤ 451
  · exact h1 n d hodd hlo c1 hd hd3 hdle
  · by_cases c2 : n ≤ 455
    · exact h2 n d hodd (by obtain ⟨k, rfl⟩ := hodd; omega) c2 hd hd3 hdle
    · by_cases c3 : n ≤ 459
      · exact h3 n d hodd (by obtain ⟨k, rfl⟩ := hodd; omega) c3 hd hd3 hdle
      · exact h4 n d hodd (by obtain ⟨k, rfl⟩ := hodd; omega) hhi hd hd3 hdle

end OMA.R_OeisA115257_conjecture_R1_H1_R1_H3_R2_H3_R1_H2_R1_H4_R1_H1_R1
