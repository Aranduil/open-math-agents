import Mathlib

/-!
# One-way permutations from one-way functions

Source: https://vaclavrozhon.github.io/TCS500/catalog.csv
Reference: TCS500 (TCS-6546),
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupB/Circuits.lean#L102
Credit: @sbkoth

Open problem: does the existence of a classical length-regular one-way function secure against
all nonuniform polynomial-size classical adversaries imply the existence of an efficiently
generated public-key family of one-way permutations on full Boolean cubes `{0, 1}^{m(n)}`,
with the same adversary convention? (No trapdoor is required.)

Conventions:
* Deterministic polynomial-time computability (`PolyTime`) is modeled by Mathlib's
  `Turing.TM2ComputableInPolyTime` on `List Bool` with finite stack alphabets
  `∀ k, Finite (machine.tm.Γ k)`.
* Nonuniform polynomial-time randomized adversaries are modeled by a `PolyTime` algorithm
  `A`, a coin-count polynomial `coinPoly`, an advice-length polynomial `advPoly`, and an
  arbitrary advice family `ad : ℕ → List Bool` with `(ad n).length ≤ advPoly.eval n`.
* A function `f` is `LengthRegular` if there is a unary-poly-time computable length function
  `l : ℕ → ℕ` such that `(f w).length = l w.length` for all `w`.
* A public-key family `(m, gen, eval, genCoins)` has `m n ≥ n` (unary-poly-time computable),
  `PolyTime gen`, `PolyTime eval`, and for every `n ≥ 1` and every coin string
  `g ∈ {0,1}^{genCoins(n)}`, the map `x ↦ eval(encTuple [encUnary n, gen(encUnary n ++ g), x])`
  is a length-preserving bijection on `{0, 1}^{m n}` (length `m n` and injective on the
  finite cube `Fin (m n) → Bool`).
* `Negligible p` means `∀ d ≥ 1, ∃ N, ∀ n ≥ N, p n ≤ 1 / n^d`.
* `main` states the affirmative implication. (A proof of either `main` or its negation
  resolves the problem.)
-/

namespace OMA.S_tcs500_6546_one_way_permutations_from_one_way_functi

/-- Self-delimiting binary encoding of a bit string. -/
def encBits (x : List Bool) : List Bool :=
  x.flatMap (fun b => [true, b]) ++ [false, false]

/-- Unambiguous binary encoding of a list of bit strings. -/
def encTuple (xs : List (List Bool)) : List Bool :=
  xs.flatMap (fun x => true :: encBits x) ++ [false]

/-- Unary encoding of a natural number (`1^n 0`). -/
def encUnary (n : ℕ) : List Bool :=
  List.replicate n true ++ [false]

/-- Deterministic polynomial-time computability on Boolean strings via a finite-alphabet TM2
machine. -/
def PolyTime (f : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) f,
    ∀ k, Finite (machine.tm.Γ k)

/-- Unary-polynomial-time computability of a length function `l : ℕ → ℕ`. -/
def UnaryPolyTime (l : ℕ → ℕ) : Prop :=
  ∃ g : List Bool → List Bool,
    PolyTime g ∧ ∀ n : ℕ, g (encUnary n) = encUnary (l n)

/-- `f` is length-regular if its output length depends only on input length via a
unary-polynomial-time function. -/
def LengthRegular (f : List Bool → List Bool) : Prop :=
  ∃ l : ℕ → ℕ, UnaryPolyTime l ∧ ∀ w : List Bool, (f w).length = l w.length

/-- Negligibility: bounded above by `1 / n^d` for all sufficiently large `n`, for every
`d ≥ 1`. -/
def Negligible (p : ℕ → ℝ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ N : ℕ, ∀ n ≥ N, p n ≤ 1 / (n : ℝ) ^ d

/-- Finite uniform average over a Boolean cube `Fin k → Bool`. -/
noncomputable def avgCube (k : ℕ) (g : (Fin k → Bool) → ℝ) : ℝ :=
  (∑ x : Fin k → Bool, g x) / (2 : ℝ) ^ k

/-- Polynomial-bounded nonuniform advice family. -/
def AdviceOK (ad : ℕ → List Bool) : Prop :=
  ∃ p : Polynomial ℕ, ∀ n : ℕ, (ad n).length ≤ p.eval n

/-- Classical one-way function secure against all nonuniform polynomial-size adversaries. -/
def IsNonuniformOWF (f : List Bool → List Bool) : Prop :=
  PolyTime f ∧
  LengthRegular f ∧
  ∀ (A : List Bool → List Bool) (coinPoly : Polynomial ℕ),
    PolyTime A →
    ∀ ad : ℕ → List Bool, AdviceOK ad →
      Negligible (fun n : ℕ =>
        avgCube n (fun x =>
          avgCube (coinPoly.eval n) (fun r =>
            let z := A (encTuple [encUnary n, f (List.ofFn x), ad n, List.ofFn r])
            if z.length = n ∧ f z = f (List.ofFn x) then (1 : ℝ) else 0)))

/-- Efficiently generated public-key family of one-way permutations on full Boolean cubes
`{0, 1}^{m(n)}`, secure against all nonuniform polynomial-size adversaries. -/
def ExistsFamilyOWP : Prop :=
  ∃ (m : ℕ → ℕ) (gen eval : List Bool → List Bool) (genCoins : Polynomial ℕ),
    UnaryPolyTime m ∧
    PolyTime gen ∧
    PolyTime eval ∧
    (∀ n : ℕ, n ≤ m n) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ g : Fin (genCoins.eval n) → Bool,
      let pk := gen (encTuple [encUnary n, List.ofFn g])
      let F := fun x : Fin (m n) → Bool => eval (encTuple [encUnary n, pk, List.ofFn x])
      (∀ x, (F x).length = m n) ∧ Function.Injective F) ∧
    ∀ (I : List Bool → List Bool) (coinPoly : Polynomial ℕ),
      PolyTime I →
      ∀ ad : ℕ → List Bool, AdviceOK ad →
        Negligible (fun n : ℕ =>
          avgCube (genCoins.eval n) (fun g =>
            let pk := gen (encTuple [encUnary n, List.ofFn g])
            avgCube (m n) (fun x =>
              let y := eval (encTuple [encUnary n, pk, List.ofFn x])
              avgCube (coinPoly.eval n) (fun r =>
                let z := I (encTuple [encUnary n, pk, y, ad n, List.ofFn r])
                if z.length = m n ∧ eval (encTuple [encUnary n, pk, z]) = y then (1 : ℝ) else 0))))

/-- Does the existence of a classical length-regular nonuniform one-way function imply an
efficiently generated public-key family of nonuniform one-way permutations on full Boolean
cubes? (A proof of either this statement or its negation resolves the problem.) -/
theorem main : (∃ f : List Bool → List Bool, IsNonuniformOWF f) → ExistsFamilyOWP := by
  sorry

end OMA.S_tcs500_6546_one_way_permutations_from_one_way_functi
