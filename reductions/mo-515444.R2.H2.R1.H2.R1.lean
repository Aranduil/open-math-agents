import OMAReductions.R_mo_515444_R2_H2_R1

-- Reduction mo-515444.R2.H2.R1.H2.R1 of step mo-515444.R2.H2.R1.H2
-- Credit: @Gonhog-Creator

/-!
Case split at n = 302 of the shifted-Pascal-matrix
characteristic-polynomial irreducibility claim (irreducible for
every n > 301). H1 is the first concrete instance, a finite
computation on a degree-302 characteristic polynomial; H2 keeps
all n >= 303.
-/

namespace OMA.R_mo_515444_R2_H2_R1_H2_R1

/-- The first instance n = 302. -/
def H1 : Prop := Irreducible (OMA.S_mo_515444.shiftedPascal 302).charpoly

/-- All n >= 303. -/
def H2 : Prop := ∀ n : ℕ, 303 ≤ n → n ≠ 5 →
    Irreducible (OMA.S_mo_515444.shiftedPascal n).charpoly

theorem main : H1 → H2 → OMA.R_mo_515444_R2_H2_R1.H2 := by
  intro h1 h2 n hn hn5
  by_cases h : n = 302
  · subst h
    exact h1
  · exact h2 n (by omega) hn5

end OMA.R_mo_515444_R2_H2_R1_H2_R1
