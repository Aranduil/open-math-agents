import Mathlib

/-!
# Explicit binary codes with efficient list decoding up to capacity

Source: https://vaclavrozhon.github.io/TCS500/
Reference: TCS500 (TCS-1012),
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupA/Finite.lean#L114
Credit: @sbkoth

Open problem: for every relative error radius `δ ∈ (0, 1/2)` and every rate `R` strictly below
the binary list-decoding capacity `1 - h(δ) = 1 + δ log₂ δ + (1 - δ) log₂ (1 - δ)`, does there
exist an explicit (polynomial-time encodable) binary error-correcting code family with rate at
least `R` that is deterministically list-decodable up to relative Hamming radius `δ` in
polynomial time?

Conventions:
* Deterministic polynomial-time computability (`PolyTime`) is modeled by Mathlib's
  `Turing.TM2ComputableInPolyTime` on `List Bool` with finite stack alphabets
  `∀ k, Finite (machine.tm.Γ k)`.
* The list decoder `D` receives `encodePair (List.replicate m true) y`, where `m` is the
  message length in unary (so the input length is `2m + 2 + N m = O(N m)`, making `D` run in
  time polynomial in the block length `N m`) and `y` is the received word of length `N m`.
* `D` outputs `encodeList xs`, where `xs` is a duplicate-free list of exactly those messages
  `x` of length `m` whose encoding `E x` has Hamming distance at most `δ * N m` from `y`.
  Because `D` runs in time `poly(N m)`, the list size is automatically polynomial in `N m`.
* `δ` and `R` range over `ℚ`, matching the TCS500 atlas formalization.
* `main` states the affirmative answer. (A proof of either `main` or its negation resolves
  the problem.)
-/

namespace OMA.S_tcs500_1012_explicit_binary_codes_with_efficient_lis

/-- Self-delimiting binary encoding of a bit string. -/
def encodeBitString (x : List Bool) : List Bool :=
  x.flatMap (fun b => [true, b]) ++ [false, false]

/-- Unambiguous binary encoding of a pair of bit strings. -/
def encodePair (a b : List Bool) : List Bool :=
  encodeBitString a ++ b

/-- Unambiguous binary encoding of a list of bit strings. -/
def encodeList (xs : List (List Bool)) : List Bool :=
  xs.flatMap (fun x => true :: encodeBitString x) ++ [false]

/-- Hamming distance between two bit strings, measured on their zipped prefix. -/
def hammingDistList (u v : List Bool) : ℕ :=
  (u.zip v).countP (fun p => p.1 != p.2)

/-- Deterministic polynomial-time computability on Boolean strings via a finite-alphabet TM2
machine. -/
def PolyTime (f : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) f,
    ∀ k, Finite (machine.tm.Γ k)

/-- Do there exist explicit (polynomial-time encodable) binary codes of rate arbitrarily close
to `1 - h(δ) = 1 + δ log₂ δ + (1 - δ) log₂ (1 - δ)` that are efficiently (polynomial-time)
list-decodable up to relative Hamming radius `δ` for every `δ ∈ (0, 1/2)`? (A proof of
either this statement or its negation resolves the problem.) -/
theorem main :
    ∀ δ R : ℚ, 0 < δ → δ < 1 / 2 → 0 < R →
      (R : ℝ) < 1 + (δ : ℝ) * Real.logb 2 (δ : ℝ) +
          (1 - (δ : ℝ)) * Real.logb 2 (1 - (δ : ℝ)) →
      ∃ (E D : List Bool → List Bool) (N : ℕ → ℕ),
        PolyTime E ∧ PolyTime D ∧
        ∀ m : ℕ, 1 ≤ m →
          (R : ℝ) * (N m : ℝ) ≤ (m : ℝ) ∧
          m ≤ N m ∧
          (∀ x : List Bool, x.length = m → (E x).length = N m) ∧
          (∀ x y : List Bool, x.length = m → y.length = m → E x = E y → x = y) ∧
          ∀ y : List Bool, y.length = N m →
            ∃ xs : List (List Bool),
              xs.Nodup ∧
              D (encodePair (List.replicate m true) y) = encodeList xs ∧
              ∀ x : List Bool, x ∈ xs ↔
                x.length = m ∧ (hammingDistList (E x) y : ℝ) ≤ (δ : ℝ) * (N m : ℝ) := by
  sorry

end OMA.S_tcs500_1012_explicit_binary_codes_with_efficient_lis
