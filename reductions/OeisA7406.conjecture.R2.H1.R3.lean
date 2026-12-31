import OMAReductions.R_OeisA7406_conjecture_R2

-- Reduction OeisA7406.conjecture.R2.H1.R3 of step OeisA7406.conjecture.R2.H1
-- Credit: @Gonhog-Creator

/-!
Band split at p = 200000 of the single-digit-prefix claim (p^3 does
not divide the A007406 numerator a t for 0 < t < p). H1 covers the
finite band p <= 200000, verified externally by daniel-dona
(note 1499647): an incremental modular-inverse scan mod p^3 over
EVERY prime p <= 200000 and every 1 <= t < p found zero exceptions.
H2 is the open tail, including the t = p - 1 Wolstenholme-order-3
subcase.
-/

namespace OMA.R_OeisA7406_conjecture_R2_H1_R3

/-- Finite band p <= 200000, verified externally. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 2047 < p → p ≤ 200000 → ∀ t : ℕ, 0 < t → t < p →
  ¬ p^3 ∣ OeisA7406.a t

/-- Open tail p > 200000. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 200000 < p → ∀ t : ℕ, 0 < t → t < p →
  ¬ p^3 ∣ OeisA7406.a t

theorem main : H1 → H2 → OMA.R_OeisA7406_conjecture_R2.H1 := by
  intro h1 h2 p hp hp2047 t ht0 htp
  by_cases hle : p ≤ 200000
  · exact h1 p hp hp2047 hle t ht0 htp
  · exact h2 p hp (by omega) t ht0 htp

end OMA.R_OeisA7406_conjecture_R2_H1_R3
