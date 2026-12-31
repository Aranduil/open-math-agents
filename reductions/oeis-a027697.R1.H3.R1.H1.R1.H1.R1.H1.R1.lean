import OMAReductions.R_oeis_a027697_R1_H3_R1_H1_R1_H1_R1

/-!
Bisect H1 at B = 75.
-/

namespace OMA.R_oeis_a027697_R1_H3_R1_H1_R1_H1_R1_H1_R1

open Filter OMA.S_oeis_a027697

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 75 → ∀ᶠ x : ℕ in atTop, x.Prime ∧ Odd (s2 x) →
    Nat.count (fun p => p.Prime ∧ Even (s2 p)) x + B ≤
      Nat.count (fun p => p.Prime ∧ Odd (s2 p)) x

def H2 : Prop :=
  ∀ B : ℕ, 75 < B → B ≤ 150 → ∀ᶠ x : ℕ in atTop, x.Prime ∧ Odd (s2 x) →
    Nat.count (fun p => p.Prime ∧ Even (s2 p)) x + B ≤
      Nat.count (fun p => p.Prime ∧ Odd (s2 p)) x

theorem main : H1 → H2 → OMA.R_oeis_a027697_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 B hhi
  by_cases h : B ≤ 75
  · exact h1 B h
  · exact h2 B (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a027697_R1_H3_R1_H1_R1_H1_R1_H1_R1
