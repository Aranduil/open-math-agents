import OMAReductions.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1

/-!
Bisect H1 at p = 75.
-/

namespace OMA.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1

open Finset
open FactorialLift Finset

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 75 → p.Prime → 31 ≤ p → p ≤ 126 →
    Set.Finite {m : ℕ | 10^24 ≤ m % 122529844256906551386796875 ∧ 2 ∣ m ∧
      m^p % (32 : ℕ).factorial = 8222849559180206894479229780492288 ∧
      ∀ j : ℕ, 32 ≤ j → m^p / j.factorial % (j+1) ≤ 1}

def H2 : Prop :=
  ∀ p : ℕ, 75 < p → p ≤ 150 → p.Prime → 31 ≤ p → p ≤ 126 →
    Set.Finite {m : ℕ | 10^24 ≤ m % 122529844256906551386796875 ∧ 2 ∣ m ∧
      m^p % (32 : ℕ).factorial = 8222849559180206894479229780492288 ∧
      ∀ j : ℕ, 32 ≤ j → m^p / j.factorial % (j+1) ≤ 1}

theorem main : H1 → H2 → OMA.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 p hhi
  by_cases h : p ≤ 75
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
