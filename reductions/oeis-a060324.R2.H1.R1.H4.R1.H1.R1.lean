import OMAReductions.R_oeis_a060324_R2_H1_R1_H4_R1

/-!
Bisect H1 band (11000, 12000] at n = 11500.
-/

namespace OMA.R_oeis_a060324_R2_H1_R1_H4_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 11000 < n → n ≤ 11500 → Even n → ∃ q : ℕ, OMA.S_oeis_a060324.Good n q

def H2 : Prop :=
  ∀ n : ℕ, 11500 < n → n ≤ 12000 → Even n → ∃ q : ℕ, OMA.S_oeis_a060324.Good n q

theorem main : H1 → H2 → OMA.R_oeis_a060324_R2_H1_R1_H4_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 11500
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a060324_R2_H1_R1_H4_R1_H1_R1
