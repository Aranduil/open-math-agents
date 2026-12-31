import OMAReductions.R_oeis_a060324_R2_H1_R1_H4_R1_H2_R1

/-!
Refine H2 at n = 48000.
-/

namespace OMA.R_oeis_a060324_R2_H1_R1_H4_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 24000 < n → n ≤ 48000 → Even n → ∃ q : ℕ, OMA.S_oeis_a060324.Good n q

def H2 : Prop :=
  ∀ n : ℕ, 48000 < n → Even n → ∃ q : ℕ, OMA.S_oeis_a060324.Good n q

theorem main : H1 → H2 → OMA.R_oeis_a060324_R2_H1_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 48000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a060324_R2_H1_R1_H4_R1_H2_R1_H2_R1
