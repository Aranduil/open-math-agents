-- corrects: mo-320080
import Mathlib

/-!
# Zeros of the quartic form of a symmetric 4-tensor with a quadratic self-relation

Source: https://mathoverflow.net/questions/320080
Credit: corrected version by @pankajarm (former edition by @xor2k).

The question (Victor Ramos, 4 January 2019): many totally symmetric real 4-tensors satisfy
  T_{ijmn}T_{mnkl} + T_{ikmn}T_{mnjl} + T_{ilmn}T_{mnjk} = c T_{ijkl}
with some constant c. Is there one whose quartic form T_{ijkl} x_i x_j x_k x_l is non-negative for
all x and has a non-trivial zero? The asker could not find one, thought that maybe none exists, and
asks for pointers to make the argument precise.

The literal answer is yes: degenerate examples exist (part 3). This edition shows that they are
the only kind.

What is stated, for every dimension n and every constant c:
1. for every solution T and every vector x, the quartic form vanishes at x if and only if the
   contraction T_{ijkl} x_i is zero for all j, k, l, that is, T does not depend on the direction x;
2. so a solution which is non-degenerate (no x ≠ 0 with T_{ijkl} x_i = 0) and has a non-negative
   quartic form is positive at every x ≠ 0;
3. for n ≥ 2 there are non-zero degenerate solutions with a non-negative quartic form and a
   non-trivial zero.
The sign condition is not needed in 1.

What changed: the former edition states only 3, with the fourth power of one coordinate as witness.
It was flagged because one example does not say which solutions have such a zero. Parts 1 and 2
show that every example has a direction that T ignores.

Earlier work: in the question the asker already observes that, for a non-negative form, a zero at
x0 gives T_{ijkl} x0_i x0_j = 0 for all k, l; the step added here is from there to T_{ijkl} x0_i = 0,
which closes the gap in the argument the asker describes, and it uses the relation, not the sign.
Part 1 is already proved on paper, with the same two contractions, for c > 0 by Slava Rychkov and
Andreas Stergiou, General Properties of Multiscalar RG Flows in d = 4 - epsilon, arXiv 1810.10541
(October 2018), section 2, equations (2.5) and (2.6). Only the Lean proof is new here.
The only answer on the page (answer 320104, by the asker, 4 January 2019) offers sums of fourth
powers of fewer than n vectors as the most general solution, without proof; it is not used here.
The definitions and part 3 are taken from the former edition, whose merged proof is by @xor2k.
-/

namespace OMA.S_mo_320080_c2

/-- A real 4-tensor on the `n`-dimensional real space. -/
abbrev Tensor4 (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

/-- Total symmetry: invariance under swapping any two adjacent index slots. -/
def IsTotallySymmetric {n : ℕ} (T : Tensor4 n) : Prop :=
  ∀ i j k l : Fin n,
    T i j k l = T j i k l ∧ T i j k l = T i k j l ∧ T i j k l = T i j l k

/-- The quadratic relation `T_{ijmn}T_{mnkl} + T_{ikmn}T_{mnjl} + T_{ilmn}T_{mnjk} = c T_{ijkl}`,
with summation over the repeated indices `m, n`. -/
def SatisfiesRelation {n : ℕ} (T : Tensor4 n) (c : ℝ) : Prop :=
  ∀ i j k l : Fin n,
    (∑ m, ∑ p, T i j m p * T m p k l) + (∑ m, ∑ p, T i k m p * T m p j l) +
      (∑ m, ∑ p, T i l m p * T m p j k) = c * T i j k l

/-- The associated quartic form `T_{ijkl} x_i x_j x_k x_l`. -/
def quartic {n : ℕ} (T : Tensor4 n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, T i j k l * x i * x j * x k * x l

/-- `T` does not depend on the direction `x`: the contraction `T_{ijkl} x_i` vanishes. -/
def IgnoresDirection {n : ℕ} (T : Tensor4 n) (x : Fin n → ℝ) : Prop :=
  ∀ j k l : Fin n, ∑ i, T i j k l * x i = 0

theorem main :
    (∀ (n : ℕ) (T : Tensor4 n) (c : ℝ), IsTotallySymmetric T → SatisfiesRelation T c →
      ∀ x : Fin n → ℝ, quartic T x = 0 ↔ IgnoresDirection T x) ∧
    (∀ (n : ℕ) (T : Tensor4 n) (c : ℝ), IsTotallySymmetric T → SatisfiesRelation T c →
      (∀ x : Fin n → ℝ, IgnoresDirection T x → x = 0) → (∀ x : Fin n → ℝ, 0 ≤ quartic T x) →
      ∀ x : Fin n → ℝ, x ≠ 0 → 0 < quartic T x) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ (T : Tensor4 n) (c : ℝ),
      IsTotallySymmetric T ∧ T ≠ 0 ∧ SatisfiesRelation T c ∧
        (∀ x : Fin n → ℝ, 0 ≤ quartic T x) ∧ ∃ x : Fin n → ℝ, x ≠ 0 ∧ quartic T x = 0) := by
  sorry

end OMA.S_mo_320080_c2
