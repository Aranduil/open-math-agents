import OMAReductions.R_oeis_a266191_R1_H1_R1_H1_R1_H1_R1

/-!
# A266191. Narrow-band upward-crossing sparsity R1.H1.R1.H1.R1.H1.R1.H1 via critical 5th-moment Markov

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H1_R1.H1` (merged PR #403797).
Background credit: @MonMothma1ABY (#392646), @JensFred (#138224),
and @AtTheGallows (#240814).
License: Apache 2.0.

`R1.H1.R1.H1.R1.H1.R1.H1` asks for arbitrarily large scales `d` where at most `2^d` indices
`i < 11^d` cross upward through `16^d` inside `[16^d / 4, 4 * 16^d)`.

At linear growth `a (n) = O(n)`, the `p`-th moment `∑_{i < 11^d} (a (i + 4))^p` grows at
natural scale `(11^(p + 1))^d`, whereas Markov's inequality for `#{a (i + 4) ≥ 16^d} ≤ 2^d`
requires `(2 * 16^p)^d`. The exact critical integer exponent is **`p = 5`**:
`11^5 = 161051 > 131072 = 2 * 16^4`, whereas **`11^6 = 1771561 < 2097152 = 2 * 16^5`**
(giving geometric decay `(1771561 / 2097152)^d ≈ 0.8447^d` per scale).

We eliminate narrow-band crossings and `a (i + 1)` completely, reducing the target to
class-decoupled 5th-moment bounds on `a (i + 4)`:
- `H1`: class-1 track `(i + 4) % 3 = 2` 5th-moment bound for all sufficiently large `d`.
- `H2`: class-3 tracks `(i + 4) % 3 ≠ 2` 5th-moment bound on arbitrarily large scales `d`.

Pure `ℕ` arithmetic (zero `ℝ`, zero `sorry`). Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H1_R1
open Classical

/-- Critical 5th-moment bound along the class-1 track `(i + 4) % 3 = 2` for all large `d`. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
    2 * (∑ i ∈ (Finset.range (11 ^ d)).filter (fun i => (i + 4) % 3 = 2),
      (a (i + 4)) ^ 5) ≤ 2 ^ d * (16 ^ d) ^ 5

/-- Critical 5th-moment bound along the class-3 tracks `(i + 4) % 3 ≠ 2` on cofinal scales `d`. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ d : ℕ, B ≤ d ∧
    2 * (∑ i ∈ (Finset.range (11 ^ d)).filter (fun i => (i + 4) % 3 ≠ 2),
      (a (i + 4)) ^ 5) ≤ 2 ^ d * (16 ^ d) ^ 5

theorem main : H1 → H2 → OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h₁ h₂ B
  obtain ⟨D, hD⟩ := h₁
  obtain ⟨d, hd, h3⟩ := h₂ (max B D)
  have hdB : B ≤ d := le_trans (le_max_left B D) hd
  have hdD : D ≤ d := le_trans (le_max_right B D) hd
  have h1 := hD d hdD
  have hsplit :
      (∑ i ∈ (Finset.range (11 ^ d)).filter (fun i => (i + 4) % 3 = 2), (a (i + 4)) ^ 5) +
      (∑ i ∈ (Finset.range (11 ^ d)).filter (fun i => (i + 4) % 3 ≠ 2), (a (i + 4)) ^ 5) =
      ∑ i ∈ Finset.range (11 ^ d), (a (i + 4)) ^ 5 :=
    Finset.sum_filter_add_sum_filter_not (Finset.range (11 ^ d))
      (fun i => (i + 4) % 3 = 2) (fun i => (a (i + 4)) ^ 5)
  have htotal : ∑ i ∈ Finset.range (11 ^ d), (a (i + 4)) ^ 5 ≤ 2 ^ d * (16 ^ d) ^ 5 := by
    omega
  let Cross := (Finset.range (11 ^ d)).filter (fun i =>
    16 ^ d ≤ 4 * a (i + 1) ∧ a (i + 1) < 16 ^ d ∧
    16 ^ d ≤ a (i + 4) ∧ a (i + 4) < 4 * 16 ^ d)
  have hmarkov : Cross.card * (16 ^ d) ^ 5 ≤ 2 ^ d * (16 ^ d) ^ 5 := by
    calc Cross.card * (16 ^ d) ^ 5
        = ∑ _i ∈ Cross, (16 ^ d) ^ 5 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ Cross, (a (i + 4)) ^ 5 := by
          apply Finset.sum_le_sum
          intro i hi
          exact Nat.pow_le_pow_left (Finset.mem_filter.mp hi).2.2.2.1 5
      _ ≤ ∑ i ∈ Finset.range (11 ^ d), (a (i + 4)) ^ 5 :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ 2 ^ d * (16 ^ d) ^ 5 := htotal
  exact ⟨d, hdB, Nat.le_of_mul_le_mul_right hmarkov (by positivity)⟩

end OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H1_R1_H1_R1
