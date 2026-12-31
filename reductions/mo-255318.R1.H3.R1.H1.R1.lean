import OMAReductions.R_mo_255318_R1_H3_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_mo_255318_R1_H3_R1_H1_R1

open Computability
open OMA.S_mo_255318 (Word relations wordValue)

def H1 : Prop :=
  ∀ n r : ℕ, n ≤ 150 → 3 ≤ n → 2 ≤ r →
    ∃ test : Word n → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime id encodeBool test) ∧
      ∀ w, test w = true ↔ wordValue r w = 1

def H2 : Prop :=
  ∀ n r : ℕ, 150 < n → n ≤ 300 → 3 ≤ n → 2 ≤ r →
    ∃ test : Word n → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime id encodeBool test) ∧
      ∀ w, test w = true ↔ wordValue r w = 1

theorem main : H1 → H2 → OMA.R_mo_255318_R1_H3_R1.H1 := by
  intro h1 h2 n r hhi
  by_cases h : n ≤ 150
  · exact h1 n r h
  · exact h2 n r (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_255318_R1_H3_R1_H1_R1
