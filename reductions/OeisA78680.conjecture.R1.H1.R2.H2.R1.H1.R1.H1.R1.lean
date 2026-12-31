import OMAReductions.R_OeisA78680_conjecture_R1_H1_R2_H2_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_OeisA78680_conjecture_R1_H1_R2_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 75 → k = 20 ∨ k = 24 →
    (3 : ZMod (Nat.fermatNumber k)) ^ ((Nat.fermatNumber k - 1) / 2) ≠ -1

def H2 : Prop :=
  ∀ k : ℕ, 75 < k → k ≤ 150 → k = 20 ∨ k = 24 →
    (3 : ZMod (Nat.fermatNumber k)) ^ ((Nat.fermatNumber k - 1) / 2) ≠ -1

theorem main : H1 → H2 → OMA.R_OeisA78680_conjecture_R1_H1_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 75
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA78680_conjecture_R1_H1_R2_H2_R1_H1_R1_H1_R1
