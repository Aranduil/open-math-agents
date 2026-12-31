import OMAReductions.R_oeis_a027697_R1_H2_R1

/-!
Bisect H1 at x = 150.
-/

namespace OMA.R_oeis_a027697_R1_H2_R1_H1_R1

open Filter OMA.S_oeis_a027697

def H1 : Prop :=
  ∀ x : ℕ, x ≤ 150 → x.Prime ∧ Even (s2 x) →
    Nat.count (fun p => p.Prime ∧ Even (s2 p)) x ≠ 1 →
    Nat.count (fun p => p.Prime ∧ Even (s2 p)) x <
      Nat.count (fun p => p.Prime ∧ Odd (s2 p)) x

def H2 : Prop :=
  ∀ x : ℕ, 150 < x → x ≤ 300 → x.Prime ∧ Even (s2 x) →
    Nat.count (fun p => p.Prime ∧ Even (s2 p)) x ≠ 1 →
    Nat.count (fun p => p.Prime ∧ Even (s2 p)) x <
      Nat.count (fun p => p.Prime ∧ Odd (s2 p)) x

theorem main : H1 → H2 → OMA.R_oeis_a027697_R1_H2_R1.H1 := by
  intro h1 h2 x hhi
  by_cases h : x ≤ 150
  · exact h1 x h
  · exact h2 x (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a027697_R1_H2_R1_H1_R1
