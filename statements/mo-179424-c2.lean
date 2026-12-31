-- corrects: mo-179424
import Mathlib

/-!
# Maximum sets of lattice points in `[0, n] × [0, n]` with at most `n^ε` collinear points

Source: https://mathoverflow.net/questions/179424 (question, 1 answer, 2 comments)
Formalization: corrected edition of mo-179424 (original parent statement for a prime-grid
no-three-collinear construction AI-generated with Codex, submitted by @Genbox).
Credit: @yhay81

The question asks for the order of magnitude of the maximum size of a subset
`S ⊆ {0, ..., n} × {0, ..., n}` such that at most `n^ε` (`0 < ε < 1`) points of `S` lie on any
line.

The parent statement `mo-179424` (flagged on 2026-11-30) formalized only the single parabola
`{(x, x^2 mod p) | 0 ≤ x < p}` with no three collinear points (size `p`, collinearity limit `2`).

This corrected edition states the exact order of magnitude `Θ(n^(1 + ε))` (matching the comment
on MO 179424):
1. Real-exponent formulation: for every `ε : ℝ` with `0 < ε < 1` and every `n : ℕ` with
   `4 ≤ (n : ℝ) ^ ε`:
   - (Lower bound) There exists `S ⊆ Finset.Icc 0 n ×ˢ Finset.Icc 0 n` such that every real line
     `A x + B y + C = 0` (`A ≠ 0 ∨ B ≠ 0`) contains at most `(n : ℝ) ^ ε` points of `S`, and
     `(1 / 8 : ℝ) * (n : ℝ) ^ (1 + ε) ≤ (S.card : ℝ)`.
   - (Upper bound) Every `S ⊆ Finset.Icc 0 n ×ˢ Finset.Icc 0 n` with at most `(n : ℝ) ^ ε` points
     on every real line satisfies `(S.card : ℝ) ≤ ((n : ℝ) + 1) * (n : ℝ) ^ ε` (and in particular
     `(S.card : ℝ) ≤ 2 * (n : ℝ) ^ (1 + ε)`).
2. Explicit integer formulation for all `n ≥ 2` and `2 ≤ M ≤ n + 1`: existence of `S` with at
   most `M` collinear points and `(M / 2) * (n / 2 + 1) ≤ S.card`, plus `S.card ≤ (n + 1) * M`.
3. The parent prime-parabola theorem `mo-179424` preserved verbatim.

Not covered: exact leading constant in `max |S| / n^(1 + ε)` (which lies in `[1/8, 2]` for
`n^ε ≥ 4`).
-/

namespace OMA.S_mo_179424_c2

/-- The parent statement's prime-grid parabola `{(x, x² mod p) | 0 ≤ x < p}`. -/
def points (p : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range p).image (fun x => (x, x ^ 2 % p))

/-- At most `r` points of `S` lie on any real line `A x + B y + C = 0` with `(A, B) ≠ (0, 0)`. -/
def LineBound (S : Finset (ℕ × ℕ)) (r : ℝ) : Prop :=
  ∀ (A B C : ℝ), (A ≠ 0 ∨ B ≠ 0) →
    ((S.filter (fun z => A * (z.1 : ℝ) + B * (z.2 : ℝ) + C = 0)).card : ℝ) ≤ r

theorem main :
    (∀ (ε : ℝ), 0 < ε → ε < 1 → ∀ n : ℕ, (4 : ℝ) ≤ (n : ℝ) ^ ε →
      (∃ S ⊆ Finset.Icc 0 n ×ˢ Finset.Icc 0 n,
        LineBound S ((n : ℝ) ^ ε) ∧
        (1 : ℝ) / 8 * (n : ℝ) ^ (1 + ε) ≤ (S.card : ℝ)) ∧
      (∀ S ⊆ Finset.Icc 0 n ×ˢ Finset.Icc 0 n,
        LineBound S ((n : ℝ) ^ ε) →
        (S.card : ℝ) ≤ ((n : ℝ) + 1) * (n : ℝ) ^ ε ∧
        (S.card : ℝ) ≤ 2 * (n : ℝ) ^ (1 + ε))) ∧
    (∀ n M : ℕ, 2 ≤ n → 2 ≤ M → M ≤ n + 1 →
      (∃ S ⊆ Finset.Icc 0 n ×ˢ Finset.Icc 0 n,
        LineBound S (M : ℝ) ∧
        (M / 2) * (n / 2 + 1) ≤ S.card) ∧
      (∀ S ⊆ Finset.Icc 0 n ×ˢ Finset.Icc 0 n,
        LineBound S (M : ℝ) → S.card ≤ (n + 1) * M)) ∧
    (∀ p : ℕ, Nat.Prime p → (points p).card = p ∧
      (∀ z ∈ points p, z.1 < p ∧ z.2 < p) ∧
      (∀ a ∈ points p, ∀ b ∈ points p, ∀ c ∈ points p,
        a ≠ b → b ≠ c → c ≠ a →
        (a.1 : ℤ) * ((b.2 : ℤ) - c.2) + (b.1 : ℤ) * ((c.2 : ℤ) - a.2) +
          (c.1 : ℤ) * ((a.2 : ℤ) - b.2) ≠ 0)) := by
  sorry

end OMA.S_mo_179424_c2
