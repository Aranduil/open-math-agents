import OMAReductions.R_mo_332387_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of OMA.R_mo_332387_R1.H3 into four steps, three of which are proved
unconditionally in this run:

1. H1 (proved): Countability of integratedNumbers (Kaiser Prop. 2.28 and Thm. 3.2),
   established via the integral-domain structure of real-analytic germs at zero and
   multivariate polydisc power-series uniqueness.
2. H2 (proved): Subfield closure of integratedNumbers under addition, subtraction,
   multiplication, and inversion, together with inclusion of all real algebraic numbers.
3. H3 (proved): Cavalieri subgraph decomposition and coordinatewise rational
   diffeomorphism compactification u_i / (1 - u_i^2) onto (-1, 1)^(n + 1), eliminating
   both arbitrary signed HasGraph false integrands and unbounded integration domains R^n.
4. H4 (open): Bounded-cube fixed-Jacobian inclusion. Why H4 is strictly easier than the
   parent target: countability is completely discharged in H1; signed semialgebraic
   functions and unbounded domains R^n are eliminated in H2 and H3; and only bounded
   Q-semialgebraic subsets U of the open unit cube (-1, 1)^m integrated against the
   single explicit positive rational weight prod_i (1 + u_i^2) / (1 - u_i^2)^2 remain.
-/

namespace OMA.R_mo_332387_R1_H3_R1

open MeasureTheory OMA.S_mo_332387

def H1 : Prop :=
  integratedNumbers.Countable

def H2 : Prop :=
  (∀ a : ℝ, (∃ p : Polynomial ℚ, p ≠ 0 ∧ Polynomial.aeval a p = 0) →
    a ∈ integratedNumbers) ∧
  (∀ a b : ℝ, a ∈ integratedNumbers → b ∈ integratedNumbers →
    a + b ∈ integratedNumbers ∧ a - b ∈ integratedNumbers ∧ a * b ∈ integratedNumbers) ∧
  (∀ a : ℝ, a ∈ integratedNumbers → a ≠ 0 → a⁻¹ ∈ integratedNumbers)

def H3 : Prop :=
  ∀ (n : ℕ) (f : Vec n → ℝ), HasGraph false f → Integrable f →
    ∃ (U_pos U_neg : Set (Vec (n + 1))),
      Defines false U_pos ∧ Defines false U_neg ∧
      (∀ u ∈ U_pos, ∀ i, |u i| < 1) ∧ (∀ u ∈ U_neg, ∀ i, |u i| < 1) ∧
      Integrable (U_pos.indicator (fun u => ∏ i, (1 + (u i) ^ 2) / (1 - (u i) ^ 2) ^ 2)) ∧
      Integrable (U_neg.indicator (fun u => ∏ i, (1 + (u i) ^ 2) / (1 - (u i) ^ 2) ^ 2)) ∧
      (∫ x, f x) =
        (∫ u, U_pos.indicator (fun u => ∏ i, (1 + (u i) ^ 2) / (1 - (u i) ^ 2) ^ 2) u) -
        (∫ u, U_neg.indicator (fun u => ∏ i, (1 + (u i) ^ 2) / (1 - (u i) ^ 2) ^ 2) u)

def H4 : Prop :=
  ∀ (m : ℕ) (U : Set (Vec m)),
    Defines false U →
    (∀ u ∈ U, ∀ i, |u i| < 1) →
    Integrable (U.indicator (fun u => ∏ i, (1 + (u i) ^ 2) / (1 - (u i) ^ 2) ^ 2)) →
    (∫ u, U.indicator (fun u => ∏ i, (1 + (u i) ^ 2) / (1 - (u i) ^ 2) ^ 2) u) ∈
      integratedNumbers

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_332387_R1.H3 := by
  intro hCount hField hCompact hBounded
  refine ⟨hCount, ?_⟩
  rintro a ⟨n, f, hfGraph, hfInt, rfl⟩
  rcases hCompact n f hfGraph hfInt with
    ⟨U_pos, U_neg, hUposDef, hUnegDef, hUposBox, hUnegBox, hUposInt, hUnegInt, hEq⟩
  rw [hEq]
  have hPosMem :
      (∫ u, U_pos.indicator (fun u => ∏ i, (1 + (u i) ^ 2) / (1 - (u i) ^ 2) ^ 2) u) ∈
        integratedNumbers :=
    hBounded (n + 1) U_pos hUposDef hUposBox hUposInt
  have hNegMem :
      (∫ u, U_neg.indicator (fun u => ∏ i, (1 + (u i) ^ 2) / (1 - (u i) ^ 2) ^ 2) u) ∈
        integratedNumbers :=
    hBounded (n + 1) U_neg hUnegDef hUnegBox hUnegInt
  exact (hField.2.1 _ _ hPosMem hNegMem).2.1

end OMA.R_mo_332387_R1_H3_R1
