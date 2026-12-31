import OMAReductions.R_mo_80550_R2_H2_R1_H3_R1_H2_R1

/-!
Refine H2 at Y = 21200.
-/

namespace OMA.R_mo_80550_R2_H2_R1_H3_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ Y : ℕ, 10600 < Y → Y ≤ 21200 → Y < 2^60 →
    ∃ p : ℕ, Nat.Prime p ∧ p ≤ Y ∧ Y-p <
      if Y < 11000 then 36 else if Y < 31000 then 52 else
      if Y < 200000 then 86 else if Y < 42000000 then 210 else
      if Y < 1200000000 then 282 else 1476

/- Common arithmetic identities for consecutive products. -/

def H2 : Prop :=
  ∀ Y : ℕ, 21200 < Y → Y < 2^60 →
    ∃ p : ℕ, Nat.Prime p ∧ p ≤ Y ∧ Y-p <
      if Y < 11000 then 36 else if Y < 31000 then 52 else
      if Y < 200000 then 86 else if Y < 42000000 then 210 else
      if Y < 1200000000 then 282 else 1476

/- Common arithmetic identities for consecutive products. -/

theorem main : H1 → H2 → OMA.R_mo_80550_R2_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 Y hlo
  by_cases h : Y ≤ 21200
  · exact h1 Y hlo h
  · exact h2 Y (Nat.lt_of_not_ge h)

end OMA.R_mo_80550_R2_H2_R1_H3_R1_H2_R1_H2_R1
