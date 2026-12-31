-- corrects: mo-224341
import Mathlib

/-!
# Probability of a trace-zero symmetric quadratic form being nonnegative

Source: https://mathoverflow.net/questions/224341 (question and comments)
Formalization: corrected edition of mo-224341 (originally AI-generated with Codex,
submitted by @Genbox).
Credit: @yhay81

The question asks for explicit lower and upper bounds on the probability that `x^T G x ≥ 0`,
where `G` is a real symmetric `n × n` matrix of trace zero and `x` has i.i.d. coordinates
uniform on either `{-1, 1}` or `[-1, 1]`, and specifically for explicit conditions guaranteeing
`ℙ[x^T G x ≥ 0] ≥ p > 0` independent of the dimension `n`.

The parent statement `mo-224341` formalized only the `n = 2` Rademacher case. This corrected
edition states for the uniform Rademacher distribution on `{-1, 1}^n` (for all `n : ℕ` and
all real symmetric trace-zero matrices `G : Matrix (Fin n) (Fin n) ℝ`, with no further
conditions on `G`):
1. The exact second moment `𝔼[Q^2] = 2 ∑_{i ≠ j} G_{ij}^2` and sharp fourth-moment bound
   `𝔼[Q^4] ≤ 15 * (𝔼[Q^2])^2` (sharp as `n → ∞` for `J - I`).
2. The universal dimension-free lower bound `1 / 60 ≤ ℙ[x^T G x ≥ 0]`.
3. Whenever `G` has at least one nonzero off-diagonal entry, both strict tails satisfy
   `1 / 60 ≤ ℙ[x^T G x > 0]` and `1 / 60 ≤ ℙ[x^T G x < 0]`, giving the two-sided bounds
   `1 / 60 ≤ ℙ[x^T G x ≥ 0] ≤ 59 / 60` (while if all off-diagonal entries vanish, `x^T G x = 0`
   identically and `ℙ[x^T G x ≥ 0] = 1`).
4. The parent `n = 2` statement verbatim.

Not covered: the continuous uniform distribution on `[-1, 1]^n` and sharper constants than
`1 / 60`.
-/

namespace OMA.S_mo_224341_c2

/-- Rademacher sign `±1` associated with a Boolean. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- Parent `n = 2` trace-zero symmetric quadratic form, preserved from `mo-224341`. -/
def form (a b : ℝ) (v : Bool × Bool) : ℝ :=
  a * (sign v.1) ^ 2 + 2 * b * (sign v.1) * (sign v.2) - a * (sign v.2) ^ 2

/-- Parent `n = 2` count of nonnegative sign vectors, preserved from `mo-224341`. -/
noncomputable def count (a b : ℝ) : ℕ :=
  (Finset.univ.filter (fun v : Bool × Bool => 0 ≤ form a b v)).card

/-- Quadratic form `x^T G x` evaluated at a Rademacher vector `x : Fin n → Bool`. -/
def quadForm {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, G i j * sign (x i) * sign (x j)

/-- Expectation under the uniform distribution on `{-1, 1}^n`. -/
noncomputable def radExp {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ x : Fin n → Bool, f x) / (2 : ℝ) ^ n

/-- Probability under the uniform distribution on `{-1, 1}^n`. -/
noncomputable def radProb {n : ℕ} (P : (Fin n → Bool) → Prop) : ℝ :=
  open Classical in
  ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ n

theorem main :
    (∀ (n : ℕ) (G : Matrix (Fin n) (Fin n) ℝ),
      G.IsSymm → G.trace = 0 →
      (radExp (fun x => (quadForm G x) ^ 2) =
        2 * ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (G i j) ^ 2 else 0) ∧
      radExp (fun x => (quadForm G x) ^ 4) ≤
        15 * (radExp (fun x => (quadForm G x) ^ 2)) ^ 2 ∧
      (1 : ℝ) / 60 ≤ radProb (fun x => 0 ≤ quadForm G x) ∧
      ((∃ i j : Fin n, i ≠ j ∧ G i j ≠ 0) →
        (1 : ℝ) / 60 ≤ radProb (fun x => 0 < quadForm G x) ∧
        (1 : ℝ) / 60 ≤ radProb (fun x => quadForm G x < 0) ∧
        radProb (fun x => 0 ≤ quadForm G x) ≤ (59 : ℝ) / 60) ∧
      ((∀ i j : Fin n, i ≠ j → G i j = 0) →
        radProb (fun x => 0 ≤ quadForm G x) = 1)) ∧
    (∀ a b : ℝ, 2 ≤ count a b ∧ (b ≠ 0 → count a b = 2)) := by
  sorry

end OMA.S_mo_224341_c2
