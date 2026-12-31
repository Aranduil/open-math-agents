import OMAReductions.R_OeisA38552_mod_24_of_isA038552_R1_H2_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_OeisA38552_mod_24_of_isA038552_R1_H2_R1_H1_R1

open NumberField Polynomial OeisA38552
open scoped nonZeroDivisors

def H1 : Prop :=
  ∀ k n : ℕ, k ≤ 150 → Squarefree k → HasClassNumber k n → k % 8 = 3 → 3 ∣ k → (Even n ∨ k = 3) →
    ∃ m > k, Squarefree m ∧ HasClassNumber m n

def H2 : Prop :=
  ∀ k n : ℕ, 150 < k → k ≤ 300 → Squarefree k → HasClassNumber k n → k % 8 = 3 → 3 ∣ k → (Even n ∨ k = 3) →
    ∃ m > k, Squarefree m ∧ HasClassNumber m n

theorem main : H1 → H2 → OMA.R_OeisA38552_mod_24_of_isA038552_R1_H2_R1.H1 := by
  intro h1 h2 k n hhi
  by_cases h : k ≤ 150
  · exact h1 k n h
  · exact h2 k n (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA38552_mod_24_of_isA038552_R1_H2_R1_H1_R1
