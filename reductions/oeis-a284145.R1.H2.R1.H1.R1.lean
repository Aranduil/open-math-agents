import OMAReductions.R_oeis_a284145_R1_H2_R1

/-!
Bisect H1 band [1, 301] at k = 151.
-/

namespace OMA.R_oeis_a284145_R1_H2_R1_H1_R1

open OMA.S_oeis_a284145

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 151 → ∀ p : ℕ, p.Prime → ∃ t : ℕ, (pos t).2 = k ∧ p ∣ val t

def H2 : Prop :=
  ∀ k : ℕ, 151 < k → k ≤ 301 → ∀ p : ℕ, p.Prime → ∃ t : ℕ, (pos t).2 = k ∧ p ∣ val t

theorem main : H1 → H2 → OMA.R_oeis_a284145_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 151
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a284145_R1_H2_R1_H1_R1
