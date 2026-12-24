import Mathlib

/-!
# One-way functions from hardness of learning P/poly

Source: https://vaclavrozhon.github.io/TCS500/
Reference: M. Nanashima, "On the Structure of Learnability Beyond P/Poly",
APPROX/RANDOM 2021 (DOI: 10.4230/LIPIcs.APPROX/RANDOM.2021.46).
Credit: @sbkoth

Open problem: does average-case hardness of PAC learning `P/poly` (under the uniform
distribution on inputs) imply the existence of (strong, length-preserving) one-way functions?

Conventions:
* Deterministic polynomial-time computability (`PolyTime`) is modeled by Mathlib's
  `Turing.TM2ComputableInPolyTime` on `List Bool` with finite stack alphabets
  `∀ k, Finite (machine.tm.Γ k)`.
* Concepts in `P/poly` are straight-line Boolean circuits `Circuit n` (lists of `const`,
  `input`, `not`, `and`, `or` gates referencing earlier gates; out-of-range references
  evaluate to `false`).
* `AvgCaseHardToLearnPPoly` states that there exists a polynomial-time circuit sampler `G`
  (mapping `1^n 0 ++ z` for uniform `z ∈ {0,1}^{coinPoly(n)}` to `encCircuit C` with
  `C.length ≤ sizePoly(n)`) such that for every randomized polynomial-time learner `L`
  (receiving `1^n 0`, `m = samplePoly(n)` i.i.d. uniform labeled examples `(xᵢ, C(xᵢ))`,
  and `r = randPoly(n)` uniform random coin bits), for all sufficiently large `n`, the
  probability that `L` outputs the encoding of a circuit `C'` with uniform error at most
  `1/4` against `C` is strictly less than `2/3`.
* `ExistsOWF` states that there exists a length-preserving `PolyTime` function
  `f : List Bool → List Bool` that is strongly one-way: for every randomized polynomial-time
  inverter `A` and every constant `c : ℕ`, for all sufficiently large `n`, the probability
  (over uniform `x ∈ {0,1}^n` and uniform random coins `r ∈ {0,1}^{coinPoly(n)}`) that
  `A` on input `1^n 0 ++ f(x) ++ r` returns a length-`n` preimage `x'` with `f(x') = f(x)`
  is strictly less than `1 / n^c`.
* `main` states the implication `AvgCaseHardToLearnPPoly → ExistsOWF`. (A proof of either
  `main` or its negation resolves the problem.)
-/

namespace OMA.S_g_owf_from_learning_hardness

/-- A gate in a straight-line Boolean circuit on `n` input bits; gate references index into
the list of previously computed gates (out-of-range references evaluate to `false`). -/
inductive Gate (n : ℕ) : Type
  | const (val : Bool) : Gate n
  | input (i : Fin n) : Gate n
  | not (g : ℕ) : Gate n
  | and (g₁ g₂ : ℕ) : Gate n
  | or (g₁ g₂ : ℕ) : Gate n

/-- A Boolean circuit on `n` input bits represented as a finite list of gates. -/
abbrev Circuit (n : ℕ) : Type := List (Gate n)

/-- Evaluate a single gate given input bits `x` and values of preceding gates `prev`. -/
def evalGate {n : ℕ} (x : Fin n → Bool) (prev : List Bool) : Gate n → Bool
  | .const v => v
  | .input i => x i
  | .not g => !(prev.getD g false)
  | .and g₁ g₂ => prev.getD g₁ false && prev.getD g₂ false
  | .or g₁ g₂ => prev.getD g₁ false || prev.getD g₂ false

/-- Evaluate a sequence of gates left-to-right, accumulating gate outputs. -/
def evalCircuitAux {n : ℕ} (x : Fin n → Bool) : List (Gate n) → List Bool → List Bool
  | [], acc => acc
  | g :: rest, acc => evalCircuitAux x rest (acc ++ [evalGate x acc g])

/-- Output bit of Boolean circuit `C` on input `x` (the last gate's value, or `false` if
empty). -/
def evalCircuit {n : ℕ} (C : Circuit n) (x : Fin n → Bool) : Bool :=
  (evalCircuitAux x C []).getLastD false

/-- Self-delimiting binary encoding of a natural number. -/
def encNat (n : ℕ) : List Bool :=
  (Nat.bits n).flatMap (fun b => [true, b]) ++ [false, false]

/-- Prefix-free bit encoding of a single gate. -/
def encGate {n : ℕ} : Gate n → List Bool
  | .const v => [false, false, false, v]
  | .input i => [false, false, true] ++ encNat i.val
  | .not g => [false, true, false] ++ encNat g
  | .and g₁ g₂ => [false, true, true] ++ encNat g₁ ++ encNat g₂
  | .or g₁ g₂ => [true, false, false] ++ encNat g₁ ++ encNat g₂

/-- Self-delimiting bit encoding of a Boolean circuit. -/
def encCircuit {n : ℕ} (C : Circuit n) : List Bool :=
  C.flatMap (fun g => true :: encGate g) ++ [false]

/-- Unary prefix encoding of `n` (`1^n 0`). -/
def encUnary (n : ℕ) : List Bool :=
  List.replicate n true ++ [false]

/-- Input encoding for a learner receiving `n` in unary, `m` labeled examples
`(S i, C(S i))`, and random coin bits `r`. -/
def encodeSamples {n m : ℕ} (C : Circuit n) (S : Fin m → Fin n → Bool) : List Bool :=
  encUnary n ++
    (List.ofFn (fun i : Fin m => List.ofFn (S i) ++ [evalCircuit C (S i)])).flatten

/-- Deterministic polynomial-time computability on Boolean strings via a finite-alphabet TM2
machine. -/
def PolyTime (f : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) f,
    ∀ k, Finite (machine.tm.Γ k)

/-- Fraction of inputs `x ∈ {0, 1}^n` on which two circuits `C` and `C'` disagree. -/
noncomputable def uniformError {n : ℕ} (C C' : Circuit n) : ℝ :=
  ((Finset.univ.filter (fun x : Fin n → Bool =>
    evalCircuit C' x ≠ evalCircuit C x)).card : ℝ) / (2 : ℝ) ^ n

/-- Average-case hardness of PAC learning `P/poly` under the uniform distribution: there is a
polynomial-time circuit sampler `G` such that no randomized polynomial-time learner `L` can,
for infinitely many input lengths, recover a circuit with uniform error at most `1/4` with
probability at least `2/3`. -/
def AvgCaseHardToLearnPPoly : Prop :=
  ∃ (G : List Bool → List Bool) (sizePoly coinPoly : Polynomial ℕ),
    PolyTime G ∧
    (∀ n : ℕ, 1 ≤ n → ∀ z : Fin (coinPoly.eval n) → Bool,
      ∃ C : Circuit n,
        C.length ≤ sizePoly.eval n ∧
        G (encUnary n ++ List.ofFn z) = encCircuit C) ∧
    ∀ (L : List Bool → List Bool) (samplePoly randPoly : Polynomial ℕ),
      PolyTime L →
      ∃ N : ℕ, ∀ n ≥ N,
        let k := coinPoly.eval n
        let m := samplePoly.eval n
        let r := randPoly.eval n
        letI := Classical.decPred (fun t : (Fin k → Bool) × (Fin m → Fin n → Bool) × (Fin r → Bool) =>
          ∃ C C' : Circuit n,
            G (encUnary n ++ List.ofFn t.1) = encCircuit C ∧
            L (encodeSamples C t.2.1 ++ List.ofFn t.2.2) = encCircuit C' ∧
            uniformError C C' ≤ (1 : ℝ) / 4)
        ((Finset.univ.filter (fun t : (Fin k → Bool) × (Fin m → Fin n → Bool) × (Fin r → Bool) =>
          ∃ C C' : Circuit n,
            G (encUnary n ++ List.ofFn t.1) = encCircuit C ∧
            L (encodeSamples C t.2.1 ++ List.ofFn t.2.2) = encCircuit C' ∧
            uniformError C C' ≤ (1 : ℝ) / 4)).card : ℝ) * 3 <
          2 * (2 : ℝ) ^ (k + m * n + r)

/-- Existence of a length-preserving strong one-way function secure against randomized
polynomial-time adversaries. -/
def ExistsOWF : Prop :=
  ∃ f : List Bool → List Bool,
    PolyTime f ∧
    (∀ x : List Bool, (f x).length = x.length) ∧
    ∀ (A : List Bool → List Bool) (coinPoly : Polynomial ℕ),
      PolyTime A →
      ∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N,
        let r := coinPoly.eval n
        ((Finset.univ.filter (fun pair : (Fin n → Bool) × (Fin r → Bool) =>
          let x := List.ofFn pair.1
          let x' := A (encUnary n ++ f x ++ List.ofFn pair.2)
          x'.length = n ∧ f x' = f x)).card : ℝ) * (n : ℝ) ^ c <
          (2 : ℝ) ^ (n + r)

/-- Does average-case hardness of PAC learning `P/poly` imply the existence of one-way
functions? (A proof of either this statement or its negation resolves the problem.) -/
theorem main : AvgCaseHardToLearnPPoly → ExistsOWF := by
  sorry

end OMA.S_g_owf_from_learning_hardness
