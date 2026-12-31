import OMAReductions.R_mo_322271_R1_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 62468.
-/

namespace OMA.R_mo_322271_R1_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.S_mo_322271

def H1 : Prop :=
  ∀ n : ℕ, 31234 < n → n ≤ 62468 → (n % 4 = 1 ∨ n % 4 = 2) → Squarefree n →
    Rep n (fun x _ _ => x % 2 = n % 2)

def H2 : Prop :=
  ∀ n : ℕ, 62468 < n → (n % 4 = 1 ∨ n % 4 = 2) → Squarefree n →
    Rep n (fun x _ _ => x % 2 = n % 2)

theorem main : H1 → H2 → OMA.R_mo_322271_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 62468
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_322271_R1_H1_R1_H1_R1_H2_R1_H2_R1
