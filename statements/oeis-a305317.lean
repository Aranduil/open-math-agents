import Mathlib.Data.Nat.Basic
import Mathlib.Logic.ExistsUnique

/-!
# The Markoff–Frobenius uniqueness conjecture in OEIS A305317

Source: https://oeis.org/A305317 (Wolfdieter Lang, OEIS Foundation, CC BY-SA 4.0)
Problem: https://lefttosolve.com/p/oeis-a305317/
Credit: @HenryHe520

The entry uses this conjecture to index Markoff forms starting at n = 1.
We order the three entries nondecreasingly to identify permutations, allowing
ties such as (1, 1, 1) and (1, 1, 2).
-/

namespace OMA.S_oeis_a305317

def IsMarkoffTriple (x y z : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z

def IsMarkoffNumber (m : ℕ) : Prop :=
  ∃ x y z : ℕ, IsMarkoffTriple x y z ∧ max x (max y z) = m

theorem main :
    ∀ m : ℕ, IsMarkoffNumber m →
      ∃! p : ℕ × ℕ, p.1 ≤ p.2 ∧ p.2 ≤ m ∧ IsMarkoffTriple p.1 p.2 m := by
  sorry

end OMA.S_oeis_a305317
