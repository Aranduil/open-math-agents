import OMAStatements.S_mo_491563_c2

namespace OMA.R_mo_491563_c2_R1

open OMA.S_mo_491563_c2

def H1 : Prop :=
  ∀ n b e : ℕ, 1 < n → n ≤ 14 → 1 < e → centralTrinomial n ≠ b ^ e

def H2 : Prop :=
  ∀ n b e : ℕ, 14 < n → 1 < e → e % 2 = 0 → centralTrinomial n % 4 = 3 →
    centralTrinomial n ≠ b ^ e

def H3 : Prop :=
  ∀ n b e : ℕ, 14 < n → 1 < e → (e % 2 = 1 ∨ centralTrinomial n % 4 ≠ 3) →
    centralTrinomial n ≠ b ^ e

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_491563_c2.main := by
  intro h1 h2 h3 n b e hn he
  by_cases hle : n ≤ 14
  · exact h1 n b e hn hle he
  · have hgt : 14 < n := Nat.lt_of_not_ge hle
    by_cases hev : e % 2 = 0
    · by_cases hmod : centralTrinomial n % 4 = 3
      · exact h2 n b e hgt he hev hmod
      · exact h3 n b e hgt he (Or.inr hmod)
    · have hod : e % 2 = 1 := by omega
      exact h3 n b e hgt he (Or.inl hod)

end OMA.R_mo_491563_c2_R1
