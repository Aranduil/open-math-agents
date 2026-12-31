import FormalConjectures.Wikipedia.FortuneConjecture

/-!
Splits Fortune's conjecture across even (`n = 2 * k`) and odd (`n = 2 * k + 1`) indices.
-/

namespace OMA.R_FortuneConjecture_fortune_conjecture_R2

open FortuneConjecture

/-- Primality of even-indexed Fortunate numbers. -/
def H1 : Prop :=
  ∀ k : ℕ, Nat.Prime (fortunateNumber (2 * k))

/-- Primality of odd-indexed Fortunate numbers. -/
def H2 : Prop :=
  ∀ k : ℕ, Nat.Prime (fortunateNumber (2 * k + 1))

theorem main : H1 → H2 → type_of% @FortuneConjecture.fortune_conjecture := by
  intro h1 h2 n
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact h1 k
  · exact h2 k

end OMA.R_FortuneConjecture_fortune_conjecture_R2
