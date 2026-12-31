-- corrects: mo-23946
import Mathlib

/-!
# A meromorphic elementary function with zeros at exactly the positive integers

This is a corrected edition of `mo-23946`.

Source: https://mathoverflow.net/questions/23946
Parent formalization: `statements/mo-23946.lean` (no `Credit:` line on `main`).
Thread status: question (5 votes, 2 answers, 2 comments on question, 5 comments on answers).

The MathOverflow question asks whether there exists a meromorphic elementary function `f(z)`
(defined in the post's edit as a finite composition of constants, rational functions, exponentials,
and logarithms; poles are explicitly permitted by the question's (meromorphic) (also noted in
Dylan Thurston's comment to `@Allen` on answer 23947))
whose zeros are exactly the positive integers `z = 1, 2, 3, ...`.

What was wrong before. The former edition (`mo-23946`) stated only that `Real.sin (Real.pi * x)`
vanishes at exactly the integers on the real line, without addressing the question of excluding
zero and the negative integers with an elementary function, as noted in the community review
(`content/open_review.json`, date `2026-12-13`, PR `182130`).

What is stated here.
1. Using the syntax tree `ElemExpr` of finite expressions built from complex constants, the
   variable `z`, `+`, `-`, `*`, `/`, `Complex.exp`, and `Complex.log`, there exists `e : ElemExpr`
   such that `eval e` is meromorphic on `ℂ` (`MeromorphicOn (eval e) Set.univ`), its punctured limit
   is `0` at `z` if and only if `z` is a positive integer `n ≥ 1`, its meromorphic order is
   strictly positive at `z` if and only if `z` is a positive integer `n ≥ 1`, and every positive
   integer is a simple zero (`meromorphicOrderAt (eval e) n = 1`).
2. The parent statement `∀ x : ℝ, Real.sin (Real.pi * x) = 0 ↔ ∃ n : ℤ, (n : ℝ) = x` verbatim.

The witness in the proof is
`f(z) = (exp(2π i z) - 1) / (exp(2π i exp(-z log 2)) - 1)`
(which does not even use `Complex.log` as an operation, only the constant `Real.log 2`).
Its numerator has simple zeros at exactly `ℤ`. At `z = n ≥ 1`, `exp(-n log 2) = 2^(-n) ∈ (0, 1)`,
so the denominator is nonzero and `f` has a simple zero (order `1`). At `z = -m` (`m ∈ ℕ`),
`exp(m log 2) = 2^m ∈ ℤ`, so the denominator also has a simple zero and cancels the numerator,
leaving a removable singularity with nonzero limit `-1 / (2^m log 2)` (meromorphic order `0`).
At non-integers where `exp(-z log 2) ∈ ℤ`, `f` has simple poles (meromorphic order `-1`).

Not covered: whether an entire (pole-free) elementary function has zeros at exactly the positive
integers, or whether a non-nested exponential-polynomial quotient suffices.

Credit: @yhay81
-/

namespace OMA.S_mo_23946_c2

/-- Syntax tree for finite compositions of complex constants, the variable `z`, rational
operations, `exp`, and `log`. -/
inductive ElemExpr : Type
  | const : ℂ → ElemExpr
  | var : ElemExpr
  | add : ElemExpr → ElemExpr → ElemExpr
  | sub : ElemExpr → ElemExpr → ElemExpr
  | mul : ElemExpr → ElemExpr → ElemExpr
  | div : ElemExpr → ElemExpr → ElemExpr
  | exp : ElemExpr → ElemExpr
  | log : ElemExpr → ElemExpr

/-- Evaluation of an elementary expression as a function `ℂ → ℂ`. -/
noncomputable def eval : ElemExpr → ℂ → ℂ
  | .const c, _ => c
  | .var, z => z
  | .add a b, z => eval a z + eval b z
  | .sub a b, z => eval a z - eval b z
  | .mul a b, z => eval a z * eval b z
  | .div a b, z => eval a z / eval b z
  | .exp a, z => Complex.exp (eval a z)
  | .log a, z => Complex.log (eval a z)

theorem main :
    (∃ e : ElemExpr,
      MeromorphicOn (eval e) Set.univ ∧
      (∀ z : ℂ, Filter.Tendsto (eval e) (nhdsWithin z {z}ᶜ) (nhds 0) ↔
        ∃ n : ℕ, 1 ≤ n ∧ z = (n : ℂ)) ∧
      (∀ z : ℂ, (0 : WithTop ℤ) < meromorphicOrderAt (eval e) z ↔
        ∃ n : ℕ, 1 ≤ n ∧ z = (n : ℂ)) ∧
      (∀ n : ℕ, 1 ≤ n → meromorphicOrderAt (eval e) (n : ℂ) = (1 : ℤ))) ∧
    (∀ x : ℝ, Real.sin (Real.pi * x) = 0 ↔ ∃ n : ℤ, (n : ℝ) = x) := by
  sorry

end OMA.S_mo_23946_c2
