import OMAReductions.R_OeisA181391_conjecture_R2_H1_R1

/-!
Bisect H1 at m = 150.
-/

namespace OMA.R_OeisA181391_conjecture_R2_H1_R1_H1_R1

open OeisA181391

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 150 → Even m → ∃ n : ℕ, a n = m

def H2 : Prop :=
  ∀ m : ℕ, 150 < m → m ≤ 300 → Even m → ∃ n : ℕ, a n = m

theorem main : H1 → H2 → OMA.R_OeisA181391_conjecture_R2_H1_R1.H1 := by
  intro h1 h2 m hhi
  by_cases h : m ≤ 150
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA181391_conjecture_R2_H1_R1_H1_R1
