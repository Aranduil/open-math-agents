import OMAReductions.R_oeis_a338263_R1_H3_R1
import Mathlib

/-!
# Step `oeis-a338263…H3.R1.H2.R1`: split the two-element target set

`H2` of that reduction requires, for every `m % 8 = 7` above `1000`, a representation of **both** `m` and `4m`
in the form `2w² + x² + y² + z²` with a square condition:

    ∀ t ∈ ({m, 4m} : Finset ℕ), ∃ w x y z, t = 2w² + x² + y² + z² ∧ IsSquare (w (a₁x + a₂y))

The quantified set is the **literal two-element set** `{m, 4m}`, so the universal splits exactly into its two
elements — this is an identity, not an approximation:

* `H1` — the claim for `t = m`;
* `H2` — the claim for `t = 4m`.

The two are genuinely different obligations: `4m` admits the scaling `(w,x,y,z) ↦ (2w,2x,2y,2z)` which multiplies
`2w² + x² + y² + z²` by 4, but the square condition becomes `IsSquare (8 w (a₁x + a₂y))`, and 8 times a square
need not be a square — so the `4m` case needs its own construction rather than being a rescaling. `main`
reassembles with `Finset.mem_insert`/`mem_singleton`, and both hypotheses are used.
-/

-- Reduction oeis-a338263.R1.H3.R1.H2.R1 of step oeis-a338263.R1.H3.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a338263_R1_H3_R1_H2_R1

open OMA.S_oeis_a338263

/-- The claim for `t = m`. -/
def H1 : Prop :=
  ∀ ab ∈ pairs, ∀ m : ℕ, m % 8 = 7 → 1000 < m → m ∈ ({m, 4 * m} : Finset ℕ) →
    ∃ w x y z : ℕ, m = 2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (w * (ab.1 * x + ab.2 * y))

/-- The claim for `t = 4m`. -/
def H2 : Prop :=
  ∀ ab ∈ pairs, ∀ m : ℕ, m % 8 = 7 → 1000 < m → 4 * m ∈ ({m, 4 * m} : Finset ℕ) →
    ∃ w x y z : ℕ, 4 * m = 2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (w * (ab.1 * x + ab.2 * y))

theorem main : H1 → H2 → OMA.R_oeis_a338263_R1_H3_R1.H2 := by
  intro h1 h2 ab hab m hm hgt t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with h | h
  · rw [h]
    exact h1 ab hab m hm hgt (by simp)
  · rw [h]
    exact h2 ab hab m hm hgt (by simp)

end OMA.R_oeis_a338263_R1_H3_R1_H2_R1
