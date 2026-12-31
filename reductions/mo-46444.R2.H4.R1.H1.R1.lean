import OMAReductions.R_mo_46444_R2_H4_R1

/-!
Bisect H1 band (1, 301] at n = 151.
-/

namespace OMA.R_mo_46444_R2_H4_R1_H1_R1

open OMA.S_mo_46444
open Subgroup

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 151 → (∃ p k m : ℕ, p.Prime ∧ 2 ≤ k ∧ 1 < m ∧ ¬ p ∣ m ∧ n = p ^ k * m) →
    (∃ (H : Type) (_ : Group H), Nat.card H = n ∧ ¬ IsCyclic H) → ¬ HasGnu n n

def H2 : Prop :=
  ∀ n : ℕ, 151 < n → n ≤ 301 → (∃ p k m : ℕ, p.Prime ∧ 2 ≤ k ∧ 1 < m ∧ ¬ p ∣ m ∧ n = p ^ k * m) →
    (∃ (H : Type) (_ : Group H), Nat.card H = n ∧ ¬ IsCyclic H) → ¬ HasGnu n n

theorem main : H1 → H2 → OMA.R_mo_46444_R2_H4_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 151
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_46444_R2_H4_R1_H1_R1
