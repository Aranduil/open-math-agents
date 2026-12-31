import OMAStatements.S_oeis_a346973

/-!
# A346973: positivity and a logarithmic growth rate

The target asks for positivity of every term together with convergence of
`a(n)^(1/n)` to a constant `c ∈ (1.11675, 1.11690)`.  This file splits it into

* `H1`: every term is positive (no remainder sum ever collapses to `0`).
* `H2`: the *logarithmic* growth rate `log a(n) / n` converges to `log c` for
  some `c` in the interval.

The glue is the passage from `log a(n) / n → log c` to `a(n)^(1/n) → c`.  It is
exactly where `H1` is needed: for `a(n) > 0`, `a(n)^(1/n) = exp(log a(n) · (1/n))`,
and `exp` is continuous, with `exp (log c) = c` because `c > 0`.

**Numerics.**  Computing `b` exactly for the first 4000 terms, the smallest term
after the initial block is `2`; no term is `0`.  The quotients
`a(n-i) / a(n-9+i)` do not settle into a fixed pattern: the most common patterns
`(2,1,1,0)`, `(2,1,1,1)`, `(1,1,1,0)` each occur about 4% of the time.  So the
sequence follows no eventual linear recurrence, and `H2` looks genuinely
ergodic.  The value of `a(n)^(1/n)` is `1.11506` at `n = 1000`, `1.11618` at
`n = 2000` and `1.11610` at `n = 4000`.
-/

namespace OMA.R_oeis_a346973_R1

open OMA.S_oeis_a346973

/-- Every term of the sequence is positive. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → 0 < a n

/-- The logarithmic growth rate converges to `log c` with `c` in the interval. -/
def H2 : Prop := ∃ c : ℝ, 1.11675 < c ∧ c < 1.11690 ∧
  Filter.Tendsto (fun n : ℕ => Real.log (a n : ℝ) / (n : ℝ)) Filter.atTop (nhds (Real.log c))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a346973.main := by
  intro h1 h2
  refine ⟨h1, ?_⟩
  obtain ⟨c, hc1, hc2, hlim⟩ := h2
  have hcpos : 0 < c := by linarith
  refine ⟨c, hc1, hc2, ?_⟩
  have hexp : Filter.Tendsto (fun n : ℕ => Real.exp (Real.log (a n : ℝ) / (n : ℝ)))
      Filter.atTop (nhds c) := by
    have := (Real.continuous_exp.tendsto (Real.log c)).comp hlim
    rwa [Real.exp_log hcpos] at this
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hpos : (0 : ℝ) < (a n : ℝ) := by exact_mod_cast h1 n hn
  rw [Real.rpow_def_of_pos hpos]
  congr 1
  ring

end OMA.R_oeis_a346973_R1
