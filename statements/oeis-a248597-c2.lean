-- corrects: oeis-a248597
import Mathlib

/-!
Source: https://oeis.org/A248597
Credit: @eltociear
Formalization: AI-generated

We interpret “many” as infinitely many, with positive even sequence
values and nonzero signed even differences for the unrestricted question.
Zero is impossible since a product of two primes cannot be prime.
Prime indices start at zero. The two independent minima are those of
https://oeis.org/A248595 and https://oeis.org/A248596.
-/

namespace OMA.S_oeis_a248597_c2

/-- Q and R are primes with integer quotient p. -/
def admissible (p Q R : ℕ) : Prop :=
  Q.Prime ∧ R.Prime ∧ Q / R = p

/-- The gap at index n equals m. Write both minima relationally. -/
def gapAt (n m : ℕ) : Prop :=
  let p := Nat.nth Nat.Prime n
  ∃ Q R : ℕ, IsLeast {q : ℕ | ∃ r : ℕ, admissible p q r} Q ∧
    IsLeast {r : ℕ | ∃ q : ℕ, admissible p q r} R ∧ Q = p * R + m

theorem main :
    (∀ m : ℕ, 0 < m → Even m → Set.Infinite {n : ℕ | gapAt n m}) ∧
    (∀ m : ℤ, m ≠ 0 → Even m →
      Set.Infinite {t : ℕ × ℕ × ℕ | t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧
        (t.1 : ℤ) - (t.2.1 : ℤ) * (t.2.2 : ℤ) = m}) := by
  sorry

end OMA.S_oeis_a248597_c2
