import OMAReductions.R_oeis_a094709_R1_H2_R1_H2_R1

/-!
Bisect H1 band (6, 306] at n = 156.
-/

namespace OMA.R_oeis_a094709_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 6 < n → n ≤ 156 → ∃ k : ℕ, k < OMA.S_oeis_a094709.primorial n ∧ (OMA.S_oeis_a094709.primorial n - k).Prime ∧ (OMA.S_oeis_a094709.primorial n + k).Prime

def H2 : Prop :=
  ∀ n : ℕ, 156 < n → n ≤ 306 → ∃ k : ℕ, k < OMA.S_oeis_a094709.primorial n ∧ (OMA.S_oeis_a094709.primorial n - k).Prime ∧ (OMA.S_oeis_a094709.primorial n + k).Prime

theorem main : H1 → H2 → OMA.R_oeis_a094709_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 156
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a094709_R1_H2_R1_H2_R1_H1_R1
