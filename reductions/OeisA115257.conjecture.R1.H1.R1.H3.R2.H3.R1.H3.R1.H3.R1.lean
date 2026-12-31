import OMAReductions.R_OeisA115257_conjecture_R1_H1_R1_H3_R2_H3_R1_H3_R1
import Mathlib

-- Reduction OeisA115257.conjecture.R1.H1.R1.H3.R2.H3.R1.H3.R1.H3.R1 of step OeisA115257.conjecture.R1.H1.R1.H3.R2.H3.R1.H3.R1.H3
-- Splits odd n in [641, 703] into 4 sub-ranges.

namespace OMA.R_OeisA115257_conjecture_R1_H1_R1_H3_R2_H3_R1_H3_R1_H3_R1

open Polynomial Finset

def H1 : Prop :=
  ∀ n d : ℕ, Odd n → 641 ≤ n → n ≤ 655 → Odd d → 3 ≤ d → d ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ p ≤ 10000 ∧
      ∀ F : (ZMod p)[X], F.Monic → F.natDegree = d →
      ¬ F ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom:ZMod p)^2) * X^i
def H2 : Prop :=
  ∀ n d : ℕ, Odd n → 657 ≤ n → n ≤ 671 → Odd d → 3 ≤ d → d ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ p ≤ 10000 ∧
      ∀ F : (ZMod p)[X], F.Monic → F.natDegree = d →
      ¬ F ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom:ZMod p)^2) * X^i
def H3 : Prop :=
  ∀ n d : ℕ, Odd n → 673 ≤ n → n ≤ 687 → Odd d → 3 ≤ d → d ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ p ≤ 10000 ∧
      ∀ F : (ZMod p)[X], F.Monic → F.natDegree = d →
      ¬ F ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom:ZMod p)^2) * X^i
def H4 : Prop :=
  ∀ n d : ℕ, Odd n → 689 ≤ n → n ≤ 703 → Odd d → 3 ≤ d → d ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ p ≤ 10000 ∧
      ∀ F : (ZMod p)[X], F.Monic → F.natDegree = d →
      ¬ F ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom:ZMod p)^2) * X^i

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA115257_conjecture_R1_H1_R1_H3_R2_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 n d hodd hlo hhi hd hd3 hdle
  by_cases c1 : n ≤ 655
  · exact h1 n d hodd hlo c1 hd hd3 hdle
  · by_cases c2 : n ≤ 671
    · exact h2 n d hodd (by obtain ⟨k, rfl⟩ := hodd; omega) c2 hd hd3 hdle
    · by_cases c3 : n ≤ 687
      · exact h3 n d hodd (by obtain ⟨k, rfl⟩ := hodd; omega) c3 hd hd3 hdle
      · exact h4 n d hodd (by obtain ⟨k, rfl⟩ := hodd; omega) hhi hd hd3 hdle

end OMA.R_OeisA115257_conjecture_R1_H1_R1_H3_R2_H3_R1_H3_R1_H3_R1
