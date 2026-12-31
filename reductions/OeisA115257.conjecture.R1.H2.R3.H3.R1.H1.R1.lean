import OMAReductions.R_OeisA115257_conjecture_R1_H2_R3_H3_R1
import Mathlib

-- Reduction OeisA115257.conjecture.R1.H2.R3.H3.R1.H1.R1 of step OeisA115257.conjecture.R1.H2.R3.H3.R1.H1
-- Splits n in [8, 1023] into 4 sub-ranges (n < 8 is vacuous from 4 ≤ d ≤ n / 2).

namespace OMA.R_OeisA115257_conjecture_R1_H2_R3_H3_R1_H1_R1

open Polynomial Finset

def H1 : Prop :=
  ∀ n d : ℕ, 8 ≤ n → n ≤ 255 → 4 ≤ d → d ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ p ≤ 10000 ∧
      ∀ F : (ZMod p)[X], F.Monic → F.natDegree = d →
      ¬ F ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ZMod p) * X^i

def H2 : Prop :=
  ∀ n d : ℕ, 256 ≤ n → n ≤ 511 → 4 ≤ d → d ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ p ≤ 10000 ∧
      ∀ F : (ZMod p)[X], F.Monic → F.natDegree = d →
      ¬ F ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ZMod p) * X^i

def H3 : Prop :=
  ∀ n d : ℕ, 512 ≤ n → n ≤ 767 → 4 ≤ d → d ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ p ≤ 10000 ∧
      ∀ F : (ZMod p)[X], F.Monic → F.natDegree = d →
      ¬ F ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ZMod p) * X^i

def H4 : Prop :=
  ∀ n d : ℕ, 768 ≤ n → n ≤ 1023 → 4 ≤ d → d ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ p ≤ 10000 ∧
      ∀ F : (ZMod p)[X], F.Monic → F.natDegree = d →
      ¬ F ∣ ∑ i ∈ range (n+1), C (((n-i).centralBinom^2 / (n-i+1) : ℕ) : ZMod p) * X^i

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA115257_conjecture_R1_H2_R3_H3_R1.H1 := by
  intro h1 h2 h3 h4 n d hn hd4 hdle
  by_cases c1 : n ≤ 255
  · exact h1 n d (by omega) c1 hd4 hdle
  · by_cases c2 : n ≤ 511
    · exact h2 n d (by omega) c2 hd4 hdle
    · by_cases c3 : n ≤ 767
      · exact h3 n d (by omega) c3 hd4 hdle
      · exact h4 n d (by omega) (by omega) hd4 hdle

end OMA.R_OeisA115257_conjecture_R1_H2_R3_H3_R1_H1_R1
