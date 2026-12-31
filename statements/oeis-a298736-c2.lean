-- corrects: oeis-a298736
import Mathlib

/-!
Source: https://oeis.org/A298736
Credit: @max-otc
Formalization: AI-generated

The catalogue asks for nonnegativity itself. OEIS cites Phong and Dongdong
(2004, Theorem (a)) for its equivalence with Goldbach's conjecture.
We use one-based indexing, exclude 1 from composite differences and perform
the final subtraction in the integers.
-/

namespace OMA.S_oeis_a298736_c2

/-- The n-th prime, with prime 1 = 2. -/
noncomputable def pr (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- s(n): smallest even x > prime(n) with x - p composite for all primes p ≤ prime(n). -/
noncomputable def s (n : ℕ) : ℕ :=
  sInf {x : ℕ | Even x ∧ pr n < x ∧ ∀ p : ℕ, p.Prime → p ≤ pr n → (1 < x - p ∧ ¬ (x - p).Prime)}

/-- a(n) = s(n) - prime(n+1) + 3. -/
noncomputable def a (n : ℕ) : ℤ := (s n : ℤ) - (pr (n + 1) : ℤ) + 3

theorem main :
    ∀ n : ℕ, 1 ≤ n → 0 ≤ a n := by
  sorry

end OMA.S_oeis_a298736_c2
