import OMAReductions.R_mo_445673_R2_H3_R1_H2_R1

/-!
Refine H2 at n = 1216.
-/

namespace OMA.R_mo_445673_R2_H3_R1_H2_R1_H2_R1

open Polynomial
open OMA.S_mo_445673 (f U)

def H1 : Prop :=
  ∀ n : ℕ, 608 < n → n ≤ 1216 → (f n).coeff 0 = 0 → Irreducible (f n /ₘ X)

def H2 : Prop :=
  ∀ n : ℕ, 1216 < n → (f n).coeff 0 = 0 → Irreducible (f n /ₘ X)

theorem main : H1 → H2 → OMA.R_mo_445673_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1216
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_445673_R2_H3_R1_H2_R1_H2_R1
