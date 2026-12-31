import OMAReductions.R_DirichletCharacter_distinct_prop_lt_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Split the second-moment upper bound and zero-side Frobenius tail bound into three modular steps:
1. `H1`: Zero-side Frobenius tail bound and window norm positivity for all primitive `χ` and `0 < band < 1`.
2. `H2`: Prime-side second moment upper bound for `q = 1` (`riemannZeta`) with `band` close to `1`.
3. `H3`: Prime-side second moment upper bound for `1 < q` with `band` close to `1`.
All three steps are proved in this same run.
-/

namespace OMA.R_DirichletCharacter_distinct_prop_lt_R1_H1_R1_H1_R1_H3_R1_H4_R1

open Real Filter ZetaZeros MeasureTheory Set DirichletCharacter
open scoped Classical Matrix ComplexConjugate ArithmeticFunction BigOperators Topology

def H1 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
  let f := χ.LFunction
  ((∃ C b : ℝ, ∀ T ≥ b, |(N f T (2 * T) : ℝ) - T / (2 * π) * (log (q * T / (2 * π)) + 2 * log 2 - 1)| ≤ C * log T) ∧
   (∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ, (N f t (t + 1) : ℝ) ≤ A * log (|t| + 3))) →
  ∀ band : ℝ, 0 < band → band < 1 →
  ∀ ε : ℝ, 0 < ε →
  ∀ᶠ T : ℝ in atTop,
    let s := log (T / (2 * π)); let w := band * s; let d := ⌊T * w / (2 * π)⌋₊
    let g u := √(cos (√2 * u / s)) * smoothTransition (w / 2 - |u|)
    let F (z : ℂ) := ∫ u : ℝ, (g u : ℂ) * Complex.exp (Complex.I * z * u)
    let t (i : Fin d) : ℝ := T + 2 * π * i.val / w
    let r (z : ℂ) := (z - 1 / 2) / Complex.I
    let S := {z : ℂ | f z = 0 ∧ 0 < z.re ∧ z.re < 1}
    let J := nontrivialZeros f (T - √T) (2 * T + √T)
    let n2 := w * ∫ u : ℝ, g u ^ 2
    0 < n2 ∧
    (n2⁻¹) ^ 2 * ∑ i : Fin d, ∑ j : Fin d,
      ‖(∑' z : S, (analyticOrderNatAt f z : ℂ) * F (r z - t i) * F (r z - t j)) -
        ∑ᶠ z ∈ J, (analyticOrderNatAt f z : ℂ) * F (r z - t i) * F (r z - t j)‖ ^ 2 ≤
      ε * N f T (2 * T)

def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
  q = 1 →
  let f := χ.LFunction
  ((∃ C b : ℝ, ∀ T ≥ b, |(N f T (2 * T) : ℝ) - T / (2 * π) * (log (q * T / (2 * π)) + 2 * log 2 - 1)| ≤ C * log T) ∧
   (∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ, (N f t (t + 1) : ℝ) ≤ A * log (|t| + 3))) →
  ∀ δ : ℝ, 0 < δ → ∀ lower : ℝ, 0 < lower → lower < 1 →
  ∃ band : ℝ, lower < band ∧ band < 1 ∧
  ∀ᶠ T : ℝ in atTop,
    let s := log (T / (2 * π)); let w := band * s; let d := ⌊T * w / (2 * π)⌋₊
    let g u := √(cos (√2 * u / s)) * smoothTransition (w / 2 - |u|)
    let F (z : ℂ) := ∫ u : ℝ, (g u : ℂ) * Complex.exp (Complex.I * z * u)
    let t (i : Fin d) : ℝ := T + 2 * π * i.val / w
    let ν (x : ℝ) :=
      1 / (2 * π) * (Complex.digamma (1 / 4 + Complex.I * x / 2)).re - log π / (2 * π) +
      (1 / (2 * π * (1 / 4 + x ^ 2)) + 1 / π * (((exp w : ℂ) ^ (1 / 2 + Complex.I * x) - 1) / (1 / 2 + Complex.I * x)).re) +
      -(1 / π) * ∑ n ∈ Finset.Ioc 0 ⌊exp w⌋₊, Λ n / √n * cos (x * log n)
    let n2 := w * ∫ u : ℝ, g u ^ 2
    (n2⁻¹) ^ 2 * ∑ i : Fin d, ∑ j : Fin d, (∫ x, (F (x - t i : ℝ)).re * (F (x - t j : ℝ)).re * ν x) ^ 2 ≤
      (montgomeryTaylorConst⁻¹ + δ) * N f T (2 * T)

def H3 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
  1 < q →
  let f := χ.LFunction
  ((∃ C b : ℝ, ∀ T ≥ b, |(N f T (2 * T) : ℝ) - T / (2 * π) * (log (q * T / (2 * π)) + 2 * log 2 - 1)| ≤ C * log T) ∧
   (∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ, (N f t (t + 1) : ℝ) ≤ A * log (|t| + 3))) →
  ∀ δ : ℝ, 0 < δ → ∀ lower : ℝ, 0 < lower → lower < 1 →
  ∃ band : ℝ, lower < band ∧ band < 1 ∧
  ∀ᶠ T : ℝ in atTop,
    let s := log (T / (2 * π)); let w := band * s; let d := ⌊T * w / (2 * π)⌋₊
    let g u := √(cos (√2 * u / s)) * smoothTransition (w / 2 - |u|)
    let F (z : ℂ) := ∫ u : ℝ, (g u : ℂ) * Complex.exp (Complex.I * z * u)
    let t (i : Fin d) : ℝ := T + 2 * π * i.val / w
    let κ : ℕ := if χ.Even then 0 else 1
    let ν (x : ℝ) :=
      1 / (2 * π) * (log (q / π) + (Complex.digamma (1 / 4 + (κ : ℂ) / 2 + Complex.I * x / 2)).re) +
      -(1 / π) * (∑ n ∈ Finset.Ioc 0 ⌊exp w⌋₊, (Λ n : ℂ) * χ (n : ZMod q) * (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * x)).re
    let n2 := w * ∫ u : ℝ, g u ^ 2
    (n2⁻¹) ^ 2 * ∑ i : Fin d, ∑ j : Fin d, (∫ x, (F (x - t i : ℝ)).re * (F (x - t j : ℝ)).re * ν x) ^ 2 ≤
      (montgomeryTaylorConst⁻¹ + δ) * N f T (2 * T)

theorem main : H1 → H2 → H3 → OMA.R_DirichletCharacter_distinct_prop_lt_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro h1 h2 h3 q _ χ hχ f hr δ hδ lower hl0 hl1
  rcases Nat.eq_or_lt_of_le (NeZero.pos q) with hq1 | hqgt
  · have hq : q = 1 := hq1.symm
    obtain ⟨band, hbl, hb1, hP⟩ := h2 q χ hχ hq hr δ hδ lower hl0 hl1
    refine ⟨band, hbl, hb1, fun ε hε => ?_⟩
    filter_upwards [hP, h1 q χ hχ hr band (hl0.trans hbl) hb1 ε hε] with T hPT h1T
    dsimp only at hPT h1T ⊢
    simp only [hq, ↓reduceIte]
    exact ⟨h1T.1, hPT, h1T.2⟩
  · have hqne : q ≠ 1 := by omega
    obtain ⟨band, hbl, hb1, hP⟩ := h3 q χ hχ hqgt hr δ hδ lower hl0 hl1
    refine ⟨band, hbl, hb1, fun ε hε => ?_⟩
    filter_upwards [hP, h1 q χ hχ hr band (hl0.trans hbl) hb1 ε hε] with T hPT h1T
    dsimp only at hPT h1T ⊢
    simp only [hqne, ↓reduceIte]
    exact ⟨h1T.1, hPT, h1T.2⟩

end OMA.R_DirichletCharacter_distinct_prop_lt_R1_H1_R1_H1_R1_H3_R1_H4_R1
