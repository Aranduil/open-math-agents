-- corrects: oeis-a265161
import Mathlib

/-!
# A265161: Conjecture 2, with the exponent of the data

Source: https://oeis.org/A265161 (OEIS Foundation, CC BY-SA 4.0).
Credit: corrected version by @Masquer; the definitions are those of the former edition by
@marcusbuffett.

A265161 (offset 1,1): "Array A read by upward antidiagonals in which the entry in row n and
column k is defined by A(n,k) = (3/2)*(3^k - 1) + A265159(n,k), n,k >= 1", where
A265159(n,k) = 5 + 9*A005836(2^(k-1)*(2n-1)); data (antidiagonals) 8, 35, 26, 89, 107, 80, ...
(row 1 is 8, 26, 80, 242, ..., row 2 is 35, 107, 323, ...).
Conjecture recorded in the entry (L. Edson Jeffery, Dec 2015):
"Conjecture 2: A(n,k) = A191107(n)*3^k - 1."

Formalization notes.
* A005836 (offset 1) is the increasing enumeration of the numbers whose base-3 representation
  contains no digit 2: `A005836 n = Nat.nth P (n - 1)` with `P m := 2 ∉ Nat.digits 3 m`.
* A191107 (offset 1) is the increasing enumeration of the smallest set of positive integers that
  contains 1 and contains 3x-2 and 3x+1 whenever it contains x (1, 4, 10, 13, 28, ...).
* (3/2)*(3^k - 1) is written `3 * (3 ^ k - 1) / 2`, which is exact since 3^k - 1 is even.
* The identity is stated over ℤ for all n, k >= 1.

What changed. The former edition asserted that the printed line fails, which it does in the
first cell: A(1,1) = 8 while A191107(1)*3 - 1 = 2. The failure is a slip in the exponent of the
entry: the printed formula gives every row shifted by one column. This edition states the line
with the exponent `k + 1`, which is the form that the example table of the entry obeys
(1*9 - 1 = 8, 1*27 - 1 = 26, 4*9 - 1 = 35, 10*9 - 1 = 89) and the corrected form named by the
project's review of the former edition.
-/

namespace OMA.S_oeis_a265161_c2

/-- A005836 (offset 1): the `n`-th number whose base-3 representation contains no digit 2. -/
noncomputable def A005836 (n : ℕ) : ℕ := Nat.nth (fun m => 2 ∉ Nat.digits 3 m) (n - 1)

/-- The array A265159: 5 + 9*A005836(2^(k-1)*(2n-1)) for n, k >= 1. -/
noncomputable def A265159 (n k : ℕ) : ℕ := 5 + 9 * A005836 (2 ^ (k - 1) * (2 * n - 1))

/-- The array A265161: A(n,k) = (3/2)*(3^k - 1) + A265159(n,k). -/
noncomputable def A (n k : ℕ) : ℕ := 3 * (3 ^ k - 1) / 2 + A265159 n k

/-- The set generated from 1 by the rules x ↦ 3x-2 and x ↦ 3x+1. -/
inductive InA191107 : ℕ → Prop
  | base : InA191107 1
  | step1 {x : ℕ} : InA191107 x → InA191107 (3 * x - 2)
  | step2 {x : ℕ} : InA191107 x → InA191107 (3 * x + 1)

/-- A191107 (offset 1): the increasing enumeration of the generated set. -/
noncomputable def A191107 (n : ℕ) : ℕ := Nat.nth InA191107 (n - 1)

/-- Conjecture 2 with the exponent `k + 1`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k → (A n k : ℤ) = (A191107 n : ℤ) * 3 ^ (k + 1) - 1 := by
  sorry

end OMA.S_oeis_a265161_c2
