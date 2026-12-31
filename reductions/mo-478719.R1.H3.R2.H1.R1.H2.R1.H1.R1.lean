import OMAReductions.R_mo_478719_R1_H3_R2_H1_R1_H2_R1

/-!
Bisect H1 band (302, 604] at n = 453.
-/

namespace OMA.R_mo_478719_R1_H3_R2_H1_R1_H2_R1_H1_R1

open OMA.S_mo_478719 Classical

def H1 : Prop :=
  ∀ n : ℕ, 302 < n → n ≤ 453 → Even n → ∀ (X : Type), Cardinal.mk X = Cardinal.aleph n →
    ∀ p ∈ guarantees X n, p ≤ 0

def H2 : Prop :=
  ∀ n : ℕ, 453 < n → n ≤ 604 → Even n → ∀ (X : Type), Cardinal.mk X = Cardinal.aleph n →
    ∀ p ∈ guarantees X n, p ≤ 0

theorem main : H1 → H2 → OMA.R_mo_478719_R1_H3_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 453
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_478719_R1_H3_R2_H1_R1_H2_R1_H1_R1
