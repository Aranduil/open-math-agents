import OMAStatements.S_mo_428490_c2

namespace OMA.R_mo_428490_c2_R1

open OMA.S_mo_428490_c2

def H1 : Prop :=
  ∀ p : ℕ, Odd p → 3 ≤ p → p ≤ 13 →
    (test 2 7 3 (p : ℤ) p → (N 2 p).natAbs.Prime) ∧
    (test (-2) 7 3 (p : ℤ) p → (N (-2) p).natAbs.Prime)

def H2 : Prop :=
  ∀ p : ℕ, Odd p → 15 ≤ p → p ≤ 21 →
    (test 2 7 3 (p : ℤ) p → (N 2 p).natAbs.Prime) ∧
    (test (-2) 7 3 (p : ℤ) p → (N (-2) p).natAbs.Prime)

def H3 : Prop :=
  ∀ p : ℕ, Odd p → 21 < p →
    (test 2 7 3 (p : ℤ) p → (N 2 p).natAbs.Prime) ∧
    (test (-2) 7 3 (p : ℤ) p → (N (-2) p).natAbs.Prime)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_428490_c2.main := by
  intro h1 h2 h3 p hp hp3
  by_cases h13 : p ≤ 13
  · exact h1 p hp hp3 h13
  · by_cases h21 : p ≤ 21
    · have hp15 : 15 ≤ p := by
        rcases hp with ⟨k, rfl⟩
        omega
      exact h2 p hp hp15 h21
    · exact h3 p hp (Nat.lt_of_not_ge h21)

end OMA.R_mo_428490_c2_R1
