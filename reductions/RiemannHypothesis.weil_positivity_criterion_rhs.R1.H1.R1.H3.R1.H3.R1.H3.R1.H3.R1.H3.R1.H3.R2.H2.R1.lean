/-
Author: Xavier Butler (with AI research assistance).
Substantive reduction for
`RiemannHypothesis.weil_positivity_criterion_rhs.R1.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R2.H2`:
proves unconditionally that for every `t : ℝ`, the centered xi-product
`F t z = f (c + 3/2 * z) * f (c - 3/2 * z)` is even (`F t (-z) = F t z`), so every odd
derivative `iteratedDeriv (2*j + 1) (F t) 0` vanishes identically. Collapses every odd-length
Weil Taylor section `∑ i ∈ Finset.range (2*m + 1)` to the pure even-index sum
`∑ j ∈ Finset.range (m + 1)`, splitting the remaining higher-order positivity inequalities into
the degree-4 section (`m = 2`, i.e., `n = 5`, `H1`) and higher even sections (`3 ≤ m`, i.e.,
`7 ≤ n`, `H2`).
-/

import OMAReductions.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R2
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Finset.Basic

namespace OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R2_H2_R1

open Complex Finset

private lemma iteratedDeriv_even_neg {G : ℂ → ℂ} (hG : ∀ z : ℂ, G (-z) = G z) :
    ∀ k : ℕ, ∀ z : ℂ, iteratedDeriv k G (-z) = (-1 : ℂ) ^ k * iteratedDeriv k G z := by
  intro k
  induction k with
  | zero =>
    intro z
    simp [hG z]
  | succ n ih =>
    intro z
    have hfun : (fun w : ℂ => iteratedDeriv n G (-w)) =
        fun w : ℂ => (-1 : ℂ) ^ n * iteratedDeriv n G w := funext ih
    have hderiv_lhs : deriv (fun w : ℂ => iteratedDeriv n G (-w)) z =
        -iteratedDeriv (n + 1) G (-z) := by
      rw [iteratedDeriv_succ, deriv_comp_neg]
    have hderiv_rhs : deriv (fun w : ℂ => (-1 : ℂ) ^ n * iteratedDeriv n G w) z =
        (-1 : ℂ) ^ n * iteratedDeriv (n + 1) G z := by
      rw [iteratedDeriv_succ, deriv_const_mul_field]
    have heq := congrArg (fun f => deriv f z) hfun
    rw [hderiv_lhs, hderiv_rhs] at heq
    calc iteratedDeriv (n + 1) G (-z)
        = -(-iteratedDeriv (n + 1) G (-z)) := (neg_neg _).symm
      _ = -((-1 : ℂ) ^ n * iteratedDeriv (n + 1) G z) := by rw [heq]
      _ = (-1 : ℂ) ^ (n + 1) * iteratedDeriv (n + 1) G z := by
        rw [pow_succ]
        ring

private lemma iteratedDeriv_odd_zero_of_even {G : ℂ → ℂ} (hG : ∀ z : ℂ, G (-z) = G z) (j : ℕ) :
    iteratedDeriv (2 * j + 1) G 0 = 0 := by
  have h := iteratedDeriv_even_neg hG (2 * j + 1) 0
  rw [neg_zero, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul] at h
  have h2 : (2 : ℂ) * iteratedDeriv (2 * j + 1) G 0 = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma sum_range_odd_collapse {G : ℂ → ℂ} (hG : ∀ z : ℂ, G (-z) = G z) (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m + 1), (iteratedDeriv i G 0).re / (i.factorial : ℝ) =
      ∑ j ∈ Finset.range (m + 1), (iteratedDeriv (2 * j) G 0).re / ((2 * j).factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hodd : iteratedDeriv (2 * k + 1) G 0 = 0 := iteratedDeriv_odd_zero_of_even hG k
    have h2k2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [hodd, zero_re, zero_div, add_zero, h2k2, ← Finset.sum_range_succ]

/-- Pure even-index degree-4 Taylor section (`m = 2`, i.e., `n = 5`) for the centered xi-product. -/
def H1 : Prop :=
  let f := fun s : ℂ => 1 + s * (s - 1) * completedRiemannZeta₀ s
  let F := fun (t : ℝ) (z : ℂ) => f ((1 / 2 + (t : ℂ) * Complex.I) + 3 / 2 * z) *
    f ((1 / 2 + (t : ℂ) * Complex.I) - 3 / 2 * z)
  ∀ q : ℚ, 20 < q →
    0 ≤ ∑ j ∈ Finset.range 3, (iteratedDeriv (2 * j) (F q) 0).re / ((2 * j).factorial : ℝ)

/-- Higher pure even-index Taylor sections (`3 ≤ m`, i.e., `7 ≤ n`) within the logarithmic
height cutoff `3 ^ (2*m + 1) ≤ (3/2) * (10^26 * (q + 17)^10)`. -/
def H2 : Prop :=
  let f := fun s : ℂ => 1 + s * (s - 1) * completedRiemannZeta₀ s
  let F := fun (t : ℝ) (z : ℂ) => f ((1 / 2 + (t : ℂ) * Complex.I) + 3 / 2 * z) *
    f ((1 / 2 + (t : ℂ) * Complex.I) - 3 / 2 * z)
  ∀ q : ℚ, 20 < q → ∀ m : ℕ, 3 ≤ m →
    (3 : ℝ) ^ (2 * m + 1) ≤ (3 / 2) * (10 ^ 26 * ((q : ℝ) + 17) ^ 10) →
    0 ≤ ∑ j ∈ Finset.range (m + 1), (iteratedDeriv (2 * j) (F q) 0).re / ((2 * j).factorial : ℝ)

theorem main : H1 → H2 →
    OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R2.H2 := by
  intro h1 h2 q hq n hn hodd hbound
  obtain ⟨m, rfl⟩ := hodd
  let f : ℂ → ℂ := fun s => 1 + s * (s - 1) * completedRiemannZeta₀ s
  let F : ℂ → ℂ := fun z =>
    f ((1 / 2 + ((q : ℝ) : ℂ) * Complex.I) + 3 / 2 * z) *
      f ((1 / 2 + ((q : ℝ) : ℂ) * Complex.I) - 3 / 2 * z)
  have hFeven : ∀ z : ℂ, F (-z) = F z := by
    intro z
    dsimp only [F]
    rw [mul_neg, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]
  change 0 ≤ ∑ i ∈ Finset.range (2 * m + 1), (iteratedDeriv i F 0).re / (i.factorial : ℝ)
  rw [sum_range_odd_collapse hFeven m]
  have hm2 : 2 ≤ m := by omega
  by_cases hm : m = 2
  · subst hm
    exact h1 q hq
  · exact h2 q hq m (by omega) hbound

end OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R2_H2_R1
