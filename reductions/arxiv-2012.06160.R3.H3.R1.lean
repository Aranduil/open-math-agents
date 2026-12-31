import OMAReductions.R_arxiv_2012_06160_R3

-- Reduction arxiv-2012.06160.R3.H3.R1 of step arxiv-2012.06160.R3.H3
-- Credit: @Gonhog-Creator

/-!
Case split on the exponent of the eigenvalue-curve non-equality:
the squared-power identities for a, b and the inequality for c
hold for all j >= 2. The quartic j = 2 case (H1) has different
polynomial degree from the higher exponents (H2), where the
squared powers dominate the right-hand sides; each exponent
regime gets its own child.
-/

namespace OMA.R_arxiv_2012_06160_R3_H3_R1

/-- The quartic case j = 2. -/
def H1 : Prop := ∀ (j : ℕ) (a b c e f g r : ℤ), j = 2 → IsCoprime a b →
    0 < b → b < a → a < c → 0 < g → 0 < r → 0 < e → e*f = 2*a*b*c →
    IsCoprime g (a*b*c) → (∃ s t : ℤ, s*(e*g)+t*r = 2) → e*g < 2*b*r →
    4*(a^j)^2 = 2*f*r^2+(a-b+c)*e*g^2-4*b*c*g*r →
    4*(b^j)^2 = 2*f*r^2+(b-a+c)*e*g^2-4*a*c*g*r →
    4*(c^j)^2 ≠ 2*f*r^2-(a+b+c)*e*g^2+4*a*b*g*r

/-- The higher exponents j >= 3. -/
def H2 : Prop := ∀ (j : ℕ) (a b c e f g r : ℤ), 3 ≤ j → IsCoprime a b →
    0 < b → b < a → a < c → 0 < g → 0 < r → 0 < e → e*f = 2*a*b*c →
    IsCoprime g (a*b*c) → (∃ s t : ℤ, s*(e*g)+t*r = 2) → e*g < 2*b*r →
    4*(a^j)^2 = 2*f*r^2+(a-b+c)*e*g^2-4*b*c*g*r →
    4*(b^j)^2 = 2*f*r^2+(b-a+c)*e*g^2-4*a*c*g*r →
    4*(c^j)^2 ≠ 2*f*r^2-(a+b+c)*e*g^2+4*a*b*g*r

theorem main : H1 → H2 → OMA.R_arxiv_2012_06160_R3.H3 := by
  intro h1 h2 j a b c e f g r hj hcop hb hba hac hg hr he hef hgc hbz heg ha hbq
  by_cases h2e : j = 2
  · exact h1 j a b c e f g r h2e hcop hb hba hac hg hr he hef hgc hbz heg ha hbq
  · exact h2 j a b c e f g r (by omega) hcop hb hba hac hg hr he hef hgc hbz heg ha hbq

end OMA.R_arxiv_2012_06160_R3_H3_R1
