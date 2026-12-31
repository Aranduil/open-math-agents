import OMAReductions.R_arxiv_2012_06160_R1_H2_R1

-- Reduction arxiv-2012.06160.R1.H2.R1.H3.R1 of step arxiv-2012.06160.R1.H2.R1.H3
-- Credit: @Gonhog-Creator

/-!
Case split at m = 4 of the residual Diophantine non-equality in the
Fermat-variant proof of arXiv 2012.06160. The hypothesis bundle is
consistent - (m,a,b,c) = (4,23,19,24), (4,31,27,40), ... satisfy all
constraints and the non-equality - so this is a genuine residual
step. The m = 4 case carries the extra divisibility package
3 | abc and 9 | a + b - c earmarked by the parent; H2 keeps m >= 5.
-/

namespace OMA.R_arxiv_2012_06160_R1_H2_R1_H3_R1

/-- The m = 4 case, with the divisibility package applied directly. -/
def H1 : Prop := ∀ (a b c : ℤ), IsCoprime a b →
    0 < b → b < a → a < c → (3:ℤ) ∣ a*b*c ∧ (9:ℤ) ∣ a+b-c →
    2*(c-a) < b → c^(2*4) < 2*(2*(4:ℤ)+1)*a^(2*4) →
    (2*b ≤ a → (2*(4:ℤ)-1)*(c-a) < 4*b) →
    Even c → Odd a → Odd b →
    (∃ u v : ℤ, Odd u ∧ Odd v ∧ c*u = (4:ℤ)*(a+b)*v) →
    (a-b)*c^(2*4+1) ≠ (b+c)*a^(2*4+1)-(a+c)*b^(2*4+1)

/-- All remaining exponents m >= 5. -/
def H2 : Prop := ∀ (m : ℕ) (a b c : ℤ), 5 ≤ m → IsCoprime a b →
    0 < b → b < a → a < c → (m = 4 → (3:ℤ) ∣ a*b*c ∧ (9:ℤ) ∣ a+b-c) →
    2*(c-a) < b → c^(2*m) < 2*(2*(m:ℤ)+1)*a^(2*m) →
    (2*b ≤ a → (2*(m:ℤ)-1)*(c-a) < 4*b) →
    Even c → Odd a → Odd b →
    (∃ u v : ℤ, Odd u ∧ Odd v ∧ c*u = (m:ℤ)*(a+b)*v) →
    (a-b)*c^(2*m+1) ≠ (b+c)*a^(2*m+1)-(a+c)*b^(2*m+1)

theorem main : H1 → H2 → OMA.R_arxiv_2012_06160_R1_H2_R1.H3 := by
  intro h1 h2 m a b c hm hcop hb hba hac hm4 h2cb hcbnd h2ba hce hoa hob huv
  by_cases hm4eq : m = 4
  · subst hm4eq
    exact h1 a b c hcop hb hba hac (hm4 rfl) h2cb hcbnd h2ba hce hoa hob huv
  · exact h2 m a b c (by omega) hcop hb hba hac hm4 h2cb hcbnd h2ba hce hoa hob huv

end OMA.R_arxiv_2012_06160_R1_H2_R1_H3_R1
