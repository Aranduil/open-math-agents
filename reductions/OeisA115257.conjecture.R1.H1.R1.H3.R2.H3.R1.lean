import OMAReductions.R_OeisA115257_conjecture_R1_H1_R1_H3_R2
import Mathlib

-- Reduction OeisA115257.conjecture.R1.H1.R1.H3.R2.H3.R1 of step OeisA115257.conjecture.R1.H1.R1.H3.R2.H3

namespace OMA.R_OeisA115257_conjecture_R1_H1_R1_H3_R2_H3_R1

open Polynomial Finset

def H1 : Prop :=
  ∀ n d : ℕ, Odd n → 7 ≤ n → n ≤ 255 → Odd d → 3 ≤ d → d ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ p ≤ 10000 ∧
      ∀ F : (ZMod p)[X], F.Monic → F.natDegree = d →
      ¬ F ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom:ZMod p)^2) * X^i

def H2 : Prop :=
  ∀ n d : ℕ, Odd n → 257 ≤ n → n ≤ 511 → Odd d → 3 ≤ d → d ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ p ≤ 10000 ∧
      ∀ F : (ZMod p)[X], F.Monic → F.natDegree = d →
      ¬ F ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom:ZMod p)^2) * X^i

def H3 : Prop :=
  ∀ n d : ℕ, Odd n → 513 ≤ n → n ≤ 767 → Odd d → 3 ≤ d → d ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ p ≤ 10000 ∧
      ∀ F : (ZMod p)[X], F.Monic → F.natDegree = d →
      ¬ F ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom:ZMod p)^2) * X^i

def H4 : Prop :=
  ∀ n d : ℕ, Odd n → 769 ≤ n → n ≤ 1023 → Odd d → 3 ≤ d → d ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ p ≤ 10000 ∧
      ∀ F : (ZMod p)[X], F.Monic → F.natDegree = d →
      ¬ F ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom:ZMod p)^2) * X^i

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA115257_conjecture_R1_H1_R1_H3_R2.H3 := by
  intro h1 h2 h3 h4 n d hodd hnlt hd hd3 hdle
  have hn7 : 7 ≤ n := by
    obtain ⟨k, rfl⟩ := hodd
    omega
  have hn_even_excl : n ≠ 256 ∧ n ≠ 512 ∧ n ≠ 768 := by
    obtain ⟨k, rfl⟩ := hodd
    omega
  by_cases c1 : n ≤ 255
  · exact h1 n d hodd hn7 c1 hd hd3 hdle
  · by_cases c2 : n ≤ 511
    · exact h2 n d hodd (by omega) c2 hd hd3 hdle
    · by_cases c3 : n ≤ 767
      · exact h3 n d hodd (by omega) c3 hd hd3 hdle
      · exact h4 n d hodd (by omega) (by omega) hd hd3 hdle

end OMA.R_OeisA115257_conjecture_R1_H1_R1_H3_R2_H3_R1
