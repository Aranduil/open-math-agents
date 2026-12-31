import OMAStatements.S_mo_515316

namespace OMA.R_mo_515316_R1

open Filter OMA.S_mo_515316

def H1 : Prop :=
  ∀ a b : ℤ, MultiplicativelyIndependent a b → a ≠ b

def H2 : Prop :=
  ∀ a b : ℤ, MultiplicativelyIndependent a b → ∀ p : ℕ, p.Prime →
    residualIndex a b p ≤ p - 1

def H3 : Prop :=
  ∀ a b : ℤ, MultiplicativelyIndependent a b → a ≠ b →
    (∀ p : ℕ, p.Prime → residualIndex a b p ≤ p - 1) →
    ∃ A C : ℝ, ∀ᶠ x : ℝ in atTop,
      |indexSum a b x - A * Real.log (Real.log x)| ≤ C

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_515316.main := by
  intro h1 h2 h3 a b hind
  exact h3 a b hind (h1 a b hind) (h2 a b hind)

end OMA.R_mo_515316_R1
