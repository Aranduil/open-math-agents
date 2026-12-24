import Mathlib

/-!
# Noninteractive SZK versus SZK

Source: https://vaclavrozhon.github.io/TCS500/
Reference: TCS500 (TCS-7272),
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupB/Circuits.lean#L125
Credit: @sbkoth

Open problem: is `NISZK` (non-interactive statistical zero knowledge) equal to `SZK`
(statistical zero knowledge)?

By the complete problems of Sahai–Vadhan (Statistical Difference, `SD`, complete for `SZK`)
and Goldreich–Sahai–Vadhan (Statistical Difference from Uniform, `SDU`, complete for
`NISZK`), `NISZK = SZK` is equivalent to the existence of a deterministic polynomial-time
reduction mapping any pair of Boolean sampling circuits `(X, Y)` with equal output length
`s` to a Boolean sampling circuit `Z` with output length `m ≥ 3` such that:
* if `TV(law X, law Y) < 1/3`, then `TV(law Z, Unif_m) < 1/m`;
* if `TV(law X, law Y) > 2/3`, then `TV(law Z, Unif_m) > 1 - 1/m`.

Conventions:
* A sampling circuit `SampCircuit` specifies `inputs : ℕ` random input bits, a straight-line
  list of Boolean gates `gates : List (Gate inputs)` (`const`, `input`, `not`, `and`,
  `or`, referencing earlier gates; out-of-range references evaluate to `false`), and a list
  `outputs : List ℕ` of output gate indices.
* `samplingCode C` encodes `C.inputs` in unary (`1^{C.inputs} 0`), followed by the
  self-delimiting encoding of `C.gates` and `C.outputs`, charging all random input bits
  (including unused ones) in the circuit description size.
* `PolyTime` is modeled by Mathlib's `Turing.TM2ComputableInPolyTime` on `List Bool` with
  finite stack alphabets `∀ k, Finite (machine.tm.Γ k)`.
* `main` states the affirmative answer (`NISZK = SZK`). (A proof of either `main` or its
  negation resolves the problem.)
-/

namespace OMA.S_tcs500_7272_noninteractive_szk_versus_szk

/-- A gate in a straight-line Boolean circuit on `k` input bits; gate references index into
the list of previously computed gates (out-of-range references evaluate to `false`). -/
inductive Gate (k : ℕ) : Type
  | const (val : Bool) : Gate k
  | input (i : Fin k) : Gate k
  | not (g : ℕ) : Gate k
  | and (g₁ g₂ : ℕ) : Gate k
  | or (g₁ g₂ : ℕ) : Gate k

/-- A multi-output Boolean sampling circuit mapping `inputs` random bits to
`outputs.length` output bits. -/
structure SampCircuit where
  /-- Number of uniform random input bits. -/
  inputs : ℕ
  /-- Straight-line list of Boolean gates. -/
  gates : List (Gate inputs)
  /-- Gate indices specifying the output bits. -/
  outputs : List ℕ

/-- Evaluate a single gate given input bits `x` and values of preceding gates `prev`. -/
def evalGate {k : ℕ} (x : Fin k → Bool) (prev : List Bool) : Gate k → Bool
  | .const v => v
  | .input i => x i
  | .not g => !(prev.getD g false)
  | .and g₁ g₂ => prev.getD g₁ false && prev.getD g₂ false
  | .or g₁ g₂ => prev.getD g₁ false || prev.getD g₂ false

/-- Evaluate a sequence of gates left-to-right, accumulating gate outputs. -/
def evalGates {k : ℕ} (x : Fin k → Bool) : List (Gate k) → List Bool → List Bool
  | [], acc => acc
  | g :: rest, acc => evalGates x rest (acc ++ [evalGate x acc g])

/-- Evaluate a sampling circuit on random input vector `r`, returning a bit vector of length
`C.outputs.length`. -/
def evalSamp (C : SampCircuit) (r : Fin C.inputs → Bool) : Fin C.outputs.length → Bool :=
  let vals := evalGates r C.gates []
  fun i => vals.getD (C.outputs.get i) false

/-- Probability mass function of the output distribution of sampling circuit `C` under
uniform random input bits. -/
noncomputable def circuitLaw (C : SampCircuit) (z : Fin C.outputs.length → Bool) : ℝ :=
  ((Finset.univ.filter (fun r : Fin C.inputs → Bool => evalSamp C r = z)).card : ℝ) /
    (2 : ℝ) ^ C.inputs

/-- Total variation distance between two distributions on `{0, 1}^m`. -/
noncomputable def tvDist {m : ℕ} (p q : (Fin m → Bool) → ℝ) : ℝ :=
  (∑ z : Fin m → Bool, |p z - q z|) / 2

/-- Uniform distribution on `{0, 1}^m`. -/
noncomputable def unifLaw (m : ℕ) (_ : Fin m → Bool) : ℝ :=
  (2 : ℝ) ^ (-(m : ℤ))

/-- Self-delimiting binary encoding of a natural number. -/
def encNat (n : ℕ) : List Bool :=
  (Nat.bits n).flatMap (fun b => [true, b]) ++ [false, false]

/-- Prefix-free bit encoding of a single gate. -/
def encGate {k : ℕ} : Gate k → List Bool
  | .const v => [false, false, false, v]
  | .input i => [false, false, true] ++ encNat i.val
  | .not g => [false, true, false] ++ encNat g
  | .and g₁ g₂ => [false, true, true] ++ encNat g₁ ++ encNat g₂
  | .or g₁ g₂ => [true, false, false] ++ encNat g₁ ++ encNat g₂

/-- Self-delimiting binary encoding of a sampling circuit, charging all random input bits
in unary. -/
def samplingCode (C : SampCircuit) : List Bool :=
  List.replicate C.inputs true ++ [false] ++
    C.gates.flatMap (fun g => true :: encGate g) ++ [false] ++
    C.outputs.flatMap (fun idx => true :: encNat idx) ++ [false]

/-- Unambiguous binary encoding of a pair of bit strings. -/
def encPair (a b : List Bool) : List Bool :=
  a.flatMap (fun bit => [true, bit]) ++ [false, false] ++ b

/-- Deterministic polynomial-time computability on Boolean strings via a finite-alphabet TM2
machine. -/
def PolyTime (f : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) f,
    ∀ k, Finite (machine.tm.Γ k)

/-- Is `NISZK = SZK`, formulated as a polynomial-time reduction from Statistical Difference
(`SD`) to Statistical Difference from Uniform (`SDU`)? (A proof of either this statement
or its negation resolves the problem.) -/
theorem main :
    ∃ red : List Bool → List Bool,
      PolyTime red ∧
      ∀ X Y : SampCircuit,
        ∀ hlen : X.outputs.length = Y.outputs.length,
          ∃ Z : SampCircuit,
            samplingCode Z = red (encPair (samplingCode X) (samplingCode Y)) ∧
            3 ≤ Z.outputs.length ∧
            (tvDist (circuitLaw X) (fun z => circuitLaw Y (hlen ▸ z)) < (1 : ℝ) / 3 →
              tvDist (circuitLaw Z) (unifLaw Z.outputs.length) < 1 / (Z.outputs.length : ℝ)) ∧
            (tvDist (circuitLaw X) (fun z => circuitLaw Y (hlen ▸ z)) > (2 : ℝ) / 3 →
              tvDist (circuitLaw Z) (unifLaw Z.outputs.length) >
                1 - 1 / (Z.outputs.length : ℝ)) := by
  sorry

end OMA.S_tcs500_7272_noninteractive_szk_versus_szk
