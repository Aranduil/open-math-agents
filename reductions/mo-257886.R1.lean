import OMAStatements.S_mo_257886

namespace OMA.R_mo_257886_R1

open Filter PowerSeries OMA.S_mo_257886

def H1 : Prop :=
  coeff 0 normalizedDiscriminant = 1 ∧ coeff 0 eisenstein4 = 1

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ x : ℝ, 0 ≤ x → 1 ≤ coefficientCount p x

def H3 : Prop :=
  (∀ p : ℕ, p.Prime → (∀ x : ℝ, 0 ≤ x → 1 ≤ coefficientCount p x) →
    Tendsto (coefficientCount p) atTop atTop) ∧
  (∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, c * x ≤ (coefficientCount 2 x : ℝ))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_257886.main := by
  intro _h1 h2 h3
  exact ⟨fun p hp => h3.1 p hp (h2 p hp), h3.2⟩

end OMA.R_mo_257886_R1
