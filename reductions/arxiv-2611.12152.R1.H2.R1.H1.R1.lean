import OMAReductions.R_arxiv_2611_12152_R1_H2_R1
import Mathlib

/-!
# Paired zeros and the one-turn conjecture above conductor 97
Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

Mathematical derivation of H1 and the cutoff:
https://github.com/mjkang-estrella/open-math-agents/blob/8fee26d219c1f5fc97a557665a850507492125f6/research/gln-applications/one-turn/README.md

Under quadratic GRH, take partial products of half the completed
function in u = (s - 1/2)^2, using multiplicities, including at zero.
Local uniform convergence gives the coefficient limits and the last
estimate follows by taking the logarithmic derivative at s = 2m + 3/2.
This reduction does not import a GRH proof.
-/

namespace OMA.R_arxiv_2611_12152_R1_H2_R1_H1_R1

open Polynomial Filter Topology MeasureTheory

/-- Analytic input. There is no sign or monotonicity assumption on the
integrals. The last bound is a real-axis estimate on partial products. -/
def H1 : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
    χ.IsPrimitive → χ ≠ 1 → χ * χ = 1 → χ.Even → 97 < N →
    ∃ P : ℕ → ℝ[X],
      (∀ n, ∃ (c : ℝ) (l : List ℝ), 0 < c ∧ (∀ r ∈ l, 0 ≤ r) ∧
        P n = C c * (l.map (fun r => X + C r)).prod) ∧
      (∀ k : ℕ, Tendsto (fun n => ((2*k).factorial : ℝ) * (P n).coeff k) atTop
        (𝓝 (∫ t : ℝ in Set.Ioi (1 : ℝ),
          (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
            Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
          (Real.log t / 2) ^ (2 * k) * t ^ (-(3 / 4 : ℝ))))) ∧
      ∀ m : ℕ, 1 ≤ m → ∀ᶠ n in atTop,
        let v := (2*(m : ℝ)+1)^2
        (4*(m : ℝ)+1) * (P n).eval v ≤ 2*v*(derivative (P n)).eval v

/-- Coefficientwise positivity of the polynomial measuring the loss in
replacing a logarithmic derivative by a ratio of adjacent coefficients. -/
def H2 : Prop :=
  ∀ (v c : ℝ) (l : List ℝ), 0 < v → 0 < c → (∀ r ∈ l, 0 ≤ r) →
    let P := C c * (l.map (fun r => X + C r)).prod
    0 < P.eval v ∧ (∀ n, 0 ≤ P.coeff n) ∧
      ∀ n, 0 ≤ (C (P.eval v) * (C v + X) * derivative P -
        C (v * (derivative P).eval v) * P).coeff n

/-- Read a single coefficient, compare with the logarithmic derivative
bound, and account for the factorial normalization. -/
def H3 : Prop :=
  ∀ (m : ℕ) (P : ℝ[X]),
    let v := (2*(m : ℝ)+1)^2
    0 < P.eval v → 0 ≤ P.coeff m →
    0 ≤ (C (P.eval v) * (C v + X) * derivative P -
      C (v * (derivative P).eval v) * P).coeff m →
    (4*(m : ℝ)+1) * P.eval v ≤ 2*v*(derivative P).eval v →
    ((2*m).factorial : ℝ) * P.coeff m ≤ ((2*(m+1)).factorial : ℝ) * P.coeff (m+1)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2611_12152_R1_H2_R1.H1 := by
  intro input pos bound N hN χ hp hn hq he hN' _ i j hij _
  obtain ⟨P,form,lim,realAxis⟩ := input N χ hp hn hq he hN'
  apply le_of_tendsto_of_tendsto (lim j) (lim (j+1))
  filter_upwards [realAxis j (by omega)] with n h
  obtain ⟨c,l,hc,hl,e⟩ := form n
  have z := pos ((2*(j : ℝ)+1)^2) c l (by positivity) hc hl
  apply bound j (P n) _ _ _ h
  · rw [e]
    exact z.1
  · rw [e]
    exact z.2.1 j
  · rw [e]
    exact z.2.2 j

end OMA.R_arxiv_2611_12152_R1_H2_R1_H1_R1
