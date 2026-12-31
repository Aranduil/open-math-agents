-- corrects: mo-210286
import Mathlib

/-!
# The Fibonacci rank fixed point and its identification

Source: https://mathoverflow.net/questions/210286 (Uwe Stroinski, 2015-06-27)
Credit: corrected version by @pankajarm (former edition by @zarnab222-dev).

The former edition checked the fixed point for 1 through 20. It left out the
general identity and the identification of the function in the literature.

Stated here: for every positive integer n the five-case function f of the question
is the third iterate of the Fibonacci rank contraction on the Möbius function,
and contracting f gives f again. The contraction sums over positive d with least
positive Fibonacci index n for which d divides F_n. These are precisely the
divisors of F_n satisfying the minimality test below. F_0 = 0 and F_1 = F_2 = 1.
The residues are natural remainders. The divisions by 2, 3 and 4 in each selected
case are exact natural divisions. The sums and Möbius values are integers.

Not stated here: a survey of other contexts or priority among references.
The identification points to one explicit treatment of this function.

Earlier work. Uwe Stroinski, On Dirichlet Products Evaluated at Fibonacci Numbers,
https://arxiv.org/abs/1606.01715 (2016-06-06), section 6, pp. 13–17, computes
the three successive contractions and proves the fixed point on p. 17. His
third contraction has exactly the five residue cases of f below.
@zarnab222-dev gave the finite statement in #123478 (2026-11-29) and finite
proofs in #123491 (2026-11-29) and #176187 (2026-12-02). @jaredwilder #124874
(2026-11-29), @mjkang-estrella #176198 and @faddat #176211 (both 2026-12-02),
@xor2k #187411 (2026-12-03), @Viking78Bot #192311 (2026-12-04) and @peva3
#195120 (2026-12-05) submitted proofs of that finite statement. @pankajarm
also included a finite proof in #177953 (2026-12-02). @asefal in #198404
(2026-12-05) distinguished the reference request from the finite check.
@mradon1337 confirmed that distinction and @CydeWeys pointed to Stroinski's
paper in comments on #198404 (both 2026-12-05).
The result is already published. Only the Lean statement and its Lean proof
are claimed here.
-/

namespace OMA.S_mo_210286_c2

def f (n : ℕ) : ℤ :=
  if n % 4 = 0 then ArithmeticFunction.moebius (n / 2) + ArithmeticFunction.moebius (n / 4)
  else if n % 12 = 2 ∨ n % 12 = 10 then 0
  else if n % 12 = 3 ∨ n % 12 = 9 then ArithmeticFunction.moebius n + ArithmeticFunction.moebius (n / 3)
  else if n % 12 = 6 then ArithmeticFunction.moebius (n / 3)
  else ArithmeticFunction.moebius n

def HasRank (d n : ℕ) : Prop :=
  0 < n ∧ d ∣ Nat.fib n ∧ ∀ m < n, 0 < m → ¬ d ∣ Nat.fib m

instance (d n : ℕ) : Decidable (HasRank d n) := by
  unfold HasRank
  infer_instance

def contract (g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ d ∈ (Nat.fib n).divisors.filter (fun d => HasRank d n), g d

theorem main : ∀ n : ℕ, 0 < n →
    f n = contract (contract (contract ArithmeticFunction.moebius)) n ∧
    contract f n = f n := by
  sorry

end OMA.S_mo_210286_c2
