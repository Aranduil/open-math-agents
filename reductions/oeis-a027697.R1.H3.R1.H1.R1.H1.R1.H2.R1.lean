import OMAReductions.R_oeis_a027697_R1_H3_R1_H1_R1_H1_R1

/-!
Refine H2 at B = 300.
-/

namespace OMA.R_oeis_a027697_R1_H3_R1_H1_R1_H1_R1_H2_R1

open Filter OMA.S_oeis_a027697

def H1 : Prop :=
  ∀ B : ℕ, 150 < B → B ≤ 300 → B ≤ 300 → ∀ᶠ x : ℕ in atTop, x.Prime ∧ Odd (s2 x) →
    Nat.count (fun p => p.Prime ∧ Even (s2 p)) x + B ≤
      Nat.count (fun p => p.Prime ∧ Odd (s2 p)) x

def H2 : Prop :=
  ∀ B : ℕ, 300 < B → B ≤ 300 → ∀ᶠ x : ℕ in atTop, x.Prime ∧ Odd (s2 x) →
    Nat.count (fun p => p.Prime ∧ Even (s2 p)) x + B ≤
      Nat.count (fun p => p.Prime ∧ Odd (s2 p)) x

theorem main : H1 → H2 → OMA.R_oeis_a027697_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 B hlo
  by_cases h : B ≤ 300
  · exact h1 B hlo h
  · exact h2 B (Nat.lt_of_not_ge h)

end OMA.R_oeis_a027697_R1_H3_R1_H1_R1_H1_R1_H2_R1
