-- corrects: mo-334650
import Mathlib

/-!
Infinitely many distinct prime-minus-one factorizations of 4.
Source: https://mathoverflow.net/questions/334650
Credit: Sudharsan Rajendiran
Formalization: AI-generated

We choose the specific x = 4 instance of Q3 requested at the end of the
post. The source leaves general legal congruences unspecified. The sets
are unordered, multiplicities are one, and an empty product is one.
We impose no uniform bound on the sizes of the two sets.
-/

namespace OMA.S_mo_334650_c2

theorem main :
    {s : Finset ℕ × Finset ℕ | Disjoint s.1 s.2 ∧
      (∀ p ∈ s.1, p.Prime ∧ (p % 8 = 3 ∨ p % 8 = 5)) ∧
      (∀ q ∈ s.2, q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 7)) ∧
      (∏ p ∈ s.1, (p - 1)) = 4 * (∏ q ∈ s.2, (q - 1))}.Infinite := by
  sorry

end OMA.S_mo_334650_c2
