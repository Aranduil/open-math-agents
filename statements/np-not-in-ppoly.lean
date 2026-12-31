import Mathlib

/-!
# Does NP have polynomial-size circuits?

Source: R. M. Karp and R. J. Lipton, Some connections between nonuniform and uniform complexity
classes, STOC 1980; S. Arora and B. Barak, Computational Complexity, Cambridge 2009, Ch. 6;
https://arxiv.org/abs/2611.16096.
Problem: https://lefttosolve.com/cs/p/np-not-in-ppoly
Credit: @nlhoahiep

Is there a language in NP that cannot be decided by any family of Boolean circuits of polynomial
size? Exactly: some `L` in NP such that for all `c, k` infinitely many `n` have no circuit of size
at most `c (n + 1)^k` for `L` restricted to `n`-bit inputs.

Conventions:
* A language is a predicate on `List Bool`. `InNP L`: there are a polynomial `p` and a
  deterministic polynomial-time verifier `V` (Mathlib's `Turing.TM2ComputableInPolyTime` on
  `List Bool`, one output bit, finite stack alphabets) with
  `L x ↔ ∃ w, w.length ≤ p (x.length) ∧ V (pair x w) = true`, where `pair x w` doubles every bit
  of `x` (`b ↦ [true, b]`), then writes `[false, false]`, then `w`.
* Circuits are over the De Morgan basis: fan-in-2 AND and OR gates and fan-in-1 NOT gates; the
  constants `0` and `1` are available for free; the size is the number of gates. A circuit on `n`
  inputs is a list of gates; wire `i < n` is input `i`, wire `n` is the constant `false`, wire
  `n + 1` the constant `true`, and wire `n + 2 + j` is the output of gate `j`, whose own wires must
  be smaller than `n + 2 + j`. One wire is the output. (Another finite complete basis of bounded
  fan-in changes sizes by a constant factor only.)
* The circuits may depend on `n` arbitrarily (nonuniform).
* `main` states that NP is not contained in P/poly. Its negation answers the question too.
-/

namespace OMA.S_np_not_in_ppoly

/-- `f : List Bool → Bool` is computable in deterministic polynomial time by a finite-alphabet
TM2 machine. -/
def PolyTimeBool (f : List Bool → Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (fun b : Bool => [b]) f,
    ∀ k, Finite (machine.tm.Γ k)

/-- An instance and a certificate, as one bit string. -/
def pair (x w : List Bool) : List Bool :=
  x.flatMap (fun b => [true, b]) ++ [false, false] ++ w

/-- `L` is in NP: polynomially short certificates checked in deterministic polynomial time. -/
def InNP (L : List Bool → Prop) : Prop :=
  ∃ (V : List Bool → Bool) (p : Polynomial ℕ), PolyTimeBool V ∧
    ∀ x, L x ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (pair x w) = true

/-- A gate of a Boolean circuit, with the indices of the wires it reads. -/
inductive Gate
  | and (i j : ℕ)
  | or (i j : ℕ)
  | not (i : ℕ)

/-- The value of a gate, given the values `v` of the wires before it. -/
def Gate.eval (v : List Bool) : Gate → Bool
  | .and i j => v.getD i false && v.getD j false
  | .or i j => v.getD i false || v.getD j false
  | .not i => !v.getD i false

/-- The wires a gate reads. -/
def Gate.wires : Gate → List ℕ
  | .and i j => [i, j]
  | .or i j => [i, j]
  | .not i => [i]

/-- A circuit: its gates in order and its output wire. -/
structure Circuit where
  gates : List Gate
  out : ℕ

/-- On `n` inputs, every gate reads only earlier wires and the output is a wire. -/
def Circuit.Valid (C : Circuit) (n : ℕ) : Prop :=
  (∀ j : Fin C.gates.length, ∀ w ∈ C.gates[j].wires, w < n + 2 + j.val) ∧
    C.out < n + 2 + C.gates.length

/-- The output of the circuit on input `x`: the wires carry the inputs, the constants `false` and
`true`, then the values of the gates in order. -/
def Circuit.eval (C : Circuit) (x : List Bool) : Bool :=
  (C.gates.foldl (fun v g => v ++ [g.eval v]) (x ++ [false, true])).getD C.out false

/-- The circuit `C` decides `L` on the inputs of length `n`. -/
def Circuit.Decides (C : Circuit) (L : List Bool → Prop) (n : ℕ) : Prop :=
  C.Valid n ∧ ∀ x : List Bool, x.length = n → (C.eval x = true ↔ L x)

/-- Some language in NP has no polynomial-size circuits: for all `c, k` there are infinitely many
lengths `n` at which every circuit deciding it has more than `c (n + 1)^k` gates. (A proof of the
negation answers the question too.) -/
theorem main : ∃ L : List Bool → Prop, InNP L ∧
    ∀ c k N : ℕ, ∃ n ≥ N, ∀ C : Circuit, C.Decides L n → c * (n + 1) ^ k < C.gates.length := by
  sorry

end OMA.S_np_not_in_ppoly
