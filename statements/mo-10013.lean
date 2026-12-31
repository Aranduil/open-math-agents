import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Real.Basic

/-!
# How much harder can fixing k binary variables make optimization?

Source: https://mathoverflow.net/questions/10013 (Andrew)
Credit: @MacChan1203

The mathematical request at the end asks for a nontrivial example and invites
definitions of difficulty. Use the fewest leaves of a variable branch-and-bound
certificate with the continuous relaxation and the optimal incumbent supplied.
This measures certification, independently of how the incumbent was found.
No claim about the running time of unrestricted algorithms is intended.

Minimize the loss below (equivalently maximize its negative). The arguments
x, y, z are the Hamming weights of disjoint blocks of 2m+1, 2n+1 and k bits.
Every integer count in each interval occurs. The LP uses the same piecewise
linear convex objective on relaxed counts: introduce epigraph variables for
the absolute values and maxima. The count intervals are exact projections
of the boxes of unassigned bits. Each individual bit split increments either
the number of ones or the number of zeros, independently for each branch.
Thus counts encode all choices of the next variable up to within-block symmetry.
-/

namespace OMA.S_mo_10013

noncomputable def gap (m : ℕ) (x : ℝ) : ℝ := |2 * x - (2 * (m : ℝ) + 1)|

noncomputable def loss (m n : ℕ) (x y z : ℝ) : ℝ :=
  gap m x + max 0 (gap n y - min 1 z)

/-- With a ones and b zeros already assigned in a block of 2m+1 bits. -/
def Within (m a b : ℕ) (x : ℝ) : Prop :=
  (a : ℝ) ≤ x ∧ x + (b : ℝ) ≤ 2 * (m : ℝ) + 1

/-- A proof of the lower bound t with the specified number of leaves.
The first two pairs record assigned ones and zeros. For the control block
e and f are the smallest and largest possible numbers of ones. -/
inductive Cert (m n : ℕ) (t : ℝ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | leaf {a b c d e f : ℕ}
      (bound : ∀ x y z : ℝ, Within m a b x → Within n c d y →
        (e : ℝ) ≤ z → z ≤ (f : ℝ) → t ≤ loss m n x y z) :
      Cert m n t a b c d e f 1
  | first {a b c d e f l r : ℕ} (room : a + b < 2 * m + 1)
      (yes : Cert m n t (a + 1) b c d e f l) (no : Cert m n t a (b + 1) c d e f r) :
      Cert m n t a b c d e f (l + r)
  | second {a b c d e f l r : ℕ} (room : c + d < 2 * n + 1)
      (yes : Cert m n t a b (c + 1) d e f l) (no : Cert m n t a b c (d + 1) e f r) :
      Cert m n t a b c d e f (l + r)
  | control {a b c d e f l r : ℕ} (room : e < f)
      (yes : Cert m n t a b c d (e + 1) f l) (no : Cert m n t a b c d e (f - 1) r) :
      Cert m n t a b c d e f (l + r)

/-- The value is attained, bounds every binary assignment, and the smallest
certificate proving it has exactly L leaves. -/
def Exact (m n k : ℕ) (t : ℝ) (L : ℕ) : Prop :=
  loss m n m n k = t ∧
  (∀ x y z : ℕ, x ≤ 2 * m + 1 → y ≤ 2 * n + 1 → z ≤ k → t ≤ loss m n x y z) ∧
  Cert m n t 0 0 0 0 0 k L ∧
  ∀ l, Cert m n t 0 0 0 0 0 k l → L ≤ l

/-- Fixing all k controls to zero adds a constant to every best-extension
loss. Even the ranking of the remaining assignments is preserved. Yet the
optimal certificate grows by a central binomial factor, already for k = 1. -/
theorem main : ∀ m n k : ℕ, 0 < k →
    (∀ x y z : ℕ, x ≤ 2 * m + 1 → y ≤ 2 * n + 1 → 0 < z → z ≤ k →
      loss m n x y 0 = loss m n x y z + 1) ∧
    Exact m n k 1 (Nat.centralBinom (m + 1)) ∧
    Exact m n 0 2 (Nat.centralBinom (m + 1) * Nat.centralBinom (n + 1)) ∧
    2 ^ (n + 1) ≤ Nat.centralBinom (n + 1) := by
  sorry

end OMA.S_mo_10013
