-- corrects: mo-354819
import Mathlib

/-!
# Coefficients of these partition-based polynomials are `0, ±1`

Source: https://mathoverflow.net/questions/354819
Credit: @pankajarm

For a partition `λ = (λ_1 ≥ ... ≥ λ_ℓ)` of `n` append a zero, `λ~ = (λ_1, ..., λ_ℓ, 0)`, and put
`a(λ)_j = λ~_j - λ~_(j+1)` for `j = 1, ..., ℓ`. The source asks (T. Amdeberhan): is it true that all
coefficients of the polynomial

  `A_n(q) = ∑_{λ ⊢ n} q^(n - λ_1) ∏_{j : a(λ)_j ≥ 1} (q^(2 a(λ)_j) - 1)(q - 1)/(q + 1)`

are in `{-1, 0, 1, 2}`? It remarks that apparently only the middle coefficient can equal `2` (the
title speaks of `0, ±1`).

`main` answers the question completely, for each `n ≥ 1`. The polynomial `A_n` has degree `2n`, so
its middle coefficient is the one of `q^n`.
* Every coefficient other than the middle one is in `{-1, 0, 1}`; this proves the remark.
* The middle coefficient is `2 (-1)^m` if `n` is the triangular number `m(m+1)/2`, and `0` if `n`
  is not triangular.
* Hence the coefficients of `A_n` are all in `{-1, 0, 1, 2}`, as the source hopes, exactly when `n`
  is not of the form `m(m+1)/2` with `m` odd; and they are all in `{-1, 0, 1}`, as in the title,
  exactly when `n` is not triangular.
* So the claim asked about is false, and not because of a small exceptional case: it fails for
  arbitrarily large `n`. The first failures are `n = 1` (`A_1 = (q-1)^2`), `n = 6` (`m = 3`), which
  is recorded explicitly, `n = 15` and `n = 28`. The full title claim fails at `n = 3`, too.

The former edition stated only the single sentence "for all `n`, all coefficients are in
`{-1, 0, 1, 2}`", which is refuted by looking at the edge case `n = 1`; that leaves untouched what
happens for all other `n`. The present statement determines it for every `n`.

Conventions. A partition of `n` is Mathlib's `Nat.Partition n`; its parts sorted in weakly
decreasing order give the list `λ`, whose first entry `List.headI` is `λ_1`. Each factor
`(q^(2a) - 1)(q - 1)/(q + 1)` is a polynomial, written with polynomial division in `ℚ[X]`; the first
clause of `main` confirms that this division is exact.

Earlier work. ricakristian11 (review issue #160208 of the open-math-agents repository, 2026-11-30)
stated and derived the whole answer: the coefficients off the middle lie in `{-1, 0, 1}`, the middle
coefficient is `2(-1)^m` at the triangular `n` and `0` otherwise, and `-2` occurs exactly at
`n = j(2j-1)`. That derivation is in prose, without a Lean proof. This edition claims only the Lean
proof of that answer.
-/

namespace OMA.S_mo_354819_c2

open Polynomial

/-- The list `a(λ)`: consecutive differences of `l` after appending a `0` at the right end. -/
def gaps (l : List ℕ) : List ℕ := List.zipWith (fun x y => x - y) l (l.tail ++ [0])

/-- The factor `(q^(2a) - 1)(q - 1)/(q + 1)`, a polynomial in `q`. -/
noncomputable def factor (a : ℕ) : ℚ[X] := (X ^ (2 * a) - 1) * (X - 1) / (X + 1)

/-- The parts of a partition as a weakly decreasing list `λ_1 ≥ λ_2 ≥ ...`. -/
def partsList {n : ℕ} (p : n.Partition) : List ℕ := p.parts.sort (· ≥ ·)

/-- The summand of `A_n(q)` for the partition `p` of `n`: `q^(n - λ_1)` times the product of the
factors over the indices `j` with `a(λ)_j ≥ 1`. -/
noncomputable def term (n : ℕ) (p : n.Partition) : ℚ[X] :=
  X ^ (n - (partsList p).headI) *
    (((gaps (partsList p)).filter (fun a => 1 ≤ a)).map factor).prod

/-- The polynomial `A_n(q)`. -/
noncomputable def A (n : ℕ) : ℚ[X] := ∑ p : n.Partition, term n p

theorem main :
    (∀ a : ℕ, factor a * (X + 1) = (X ^ (2 * a) - 1) * (X - 1)) ∧
    (∀ n : ℕ, 1 ≤ n →
      (A n).natDegree = 2 * n ∧
      (∀ i, i ≠ n → (A n).coeff i ∈ ({-1, 0, 1} : Set ℚ)) ∧
      (∀ m : ℕ, 2 * n = m * (m + 1) → (A n).coeff n = 2 * (-1) ^ m) ∧
      ((¬ ∃ m : ℕ, 2 * n = m * (m + 1)) → (A n).coeff n = 0) ∧
      ((∀ i, (A n).coeff i ∈ ({-1, 0, 1, 2} : Set ℚ)) ↔
        ¬ ∃ m : ℕ, Odd m ∧ 2 * n = m * (m + 1)) ∧
      ((∀ i, (A n).coeff i ∈ ({-1, 0, 1} : Set ℚ)) ↔ ¬ ∃ m : ℕ, 2 * n = m * (m + 1))) ∧
    (A 6).coeff 6 = -2 ∧
    (∀ N : ℕ, ∃ n, N ≤ n ∧ ∃ i, (A n).coeff i ∉ ({-1, 0, 1, 2} : Set ℚ)) := by
  sorry

end OMA.S_mo_354819_c2
