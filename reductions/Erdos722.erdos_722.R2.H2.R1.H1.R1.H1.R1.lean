import OMAReductions.R_Erdos722_erdos_722_R2_H2_R1_H1_R1

/-!
Bisect H1 at r = 75.
-/

namespace OMA.R_Erdos722_erdos_722_R2_H2_R1_H1_R1_H1_R1

open Filter

def H1 : Prop :=
  ∀ r k : ℕ, r ≤ 75 → 1 ≤ r → r < k → ∀ᶠ n : ℕ in atTop,
    (r ≠ 2 ∨ k ≠ 3 ∨ ¬ (∃ m : ℕ, 2 ≤ m ∧ n = 2 ^ m - 1)) →
    (∀ i < r, (k - i).choose (r - i) ∣ (n - i).choose (r - i)) →
      ∃ H : Finset (Finset (Fin n)), H.IsBlockDesign r k

def H2 : Prop :=
  ∀ r k : ℕ, 75 < r → r ≤ 150 → 1 ≤ r → r < k → ∀ᶠ n : ℕ in atTop,
    (r ≠ 2 ∨ k ≠ 3 ∨ ¬ (∃ m : ℕ, 2 ≤ m ∧ n = 2 ^ m - 1)) →
    (∀ i < r, (k - i).choose (r - i) ∣ (n - i).choose (r - i)) →
      ∃ H : Finset (Finset (Fin n)), H.IsBlockDesign r k

theorem main : H1 → H2 → OMA.R_Erdos722_erdos_722_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 r k hhi
  by_cases h : r ≤ 75
  · exact h1 r k h
  · exact h2 r k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos722_erdos_722_R2_H2_R1_H1_R1_H1_R1
