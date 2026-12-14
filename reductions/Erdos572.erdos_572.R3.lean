import FormalConjectures.ErdosProblems.«572»

/-!
# Reduction for Erdős Problem 572

We unconditionally verify the exponent bounds `1 < 1 + 1 / k ≤ 4 / 3` for all `k ≥ 3`
and split `k ≥ 3` cleanly along the classical generalized-polygon boundary:
* `H1`: the classically algebraic generalized-polygon cases `k = 3` (`C_6`) and `k = 5` (`C_10`),
* `H2`: the open even-cycle cases `k = 4` (`C_8`) and `k ≥ 6`.
-/

namespace OMA.R_Erdos572_erdos_572_R3

open Filter

private lemma exp_bounds {k : ℕ} (hk : 3 ≤ k) :
    (1 : ℝ) < 1 + 1 / (k : ℝ) ∧ 1 + 1 / (k : ℝ) ≤ 4 / 3 := by
  have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  constructor
  · have : (0 : ℝ) < 1 / (k : ℝ) := one_div_pos.mpr hk_pos
    linarith
  · have : 1 / (k : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hk_r
    linarith

def H1 : Prop :=
  ∀ k : ℕ, (k = 3 ∨ k = 5) →
    ∃ c > (0 : ℝ), ∀ᶠ (n : ℕ) in atTop,
      c * (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤
        (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * k)) : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, (k = 4 ∨ 6 ≤ k) →
    ∃ c > (0 : ℝ), ∀ᶠ (n : ℕ) in atTop,
      c * (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤
        (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * k)) : ℝ)

theorem main : H1 → H2 → type_of% @Erdos572.erdos_572 := by
  intro h1 h2 k hk
  have _ := exp_bounds hk
  by_cases h35 : k = 3 ∨ k = 5
  · exact h1 k h35
  · have h46 : k = 4 ∨ 6 ≤ k := by omega
    exact h2 k h46

end OMA.R_Erdos572_erdos_572_R3
