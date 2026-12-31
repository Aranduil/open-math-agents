import OMAReductions.R_oeis_a004642_R2_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 1264.
-/

namespace OMA.R_oeis_a004642_R2_H2_R1_H1_R1_H2_R1_H2_R1

open Ternary

def H1 : Prop :=
  ∀ k : ℕ, 632 < k → k ≤ 1264 → ∀ w : Fin (k+1) → Fin 2, ∀ r : ℕ,
    IsLeast {a : ℕ | ∀ i : Fin (k+1), 2^a/3^i.val%3 = (w i).val+1} r →
      0 ∈ Nat.digits 3 (2^(r+2*3^k) / 3^(k+1))

def H2 : Prop :=
  ∀ k : ℕ, 1264 < k → ∀ w : Fin (k+1) → Fin 2, ∀ r : ℕ,
    IsLeast {a : ℕ | ∀ i : Fin (k+1), 2^a/3^i.val%3 = (w i).val+1} r →
      0 ∈ Nat.digits 3 (2^(r+2*3^k) / 3^(k+1))

theorem main : H1 → H2 → OMA.R_oeis_a004642_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1264
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a004642_R2_H2_R1_H1_R1_H2_R1_H2_R1
