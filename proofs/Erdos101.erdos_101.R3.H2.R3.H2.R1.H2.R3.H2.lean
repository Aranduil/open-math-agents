import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R1.H2.R3.H2.R1.H2.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R3.H2.R1.H2.R3
-- Credit: @weed1231
--
-- Restricting F to the line t ↦ p₀ + t v gives the univariate polynomial
-- P = aeval (fun i => C (v i) * X + C (p₀ i)) F, whose degree is at most the total degree of F.
-- P is nonzero because P(t₀) ≠ 0, so it has at most deg F ≤ d roots.

open MvPolynomial in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R3.H2 := by
  intro d F hF p₀ v t₀ ht₀ R
  set P : Polynomial ℝ :=
    aeval (fun i => Polynomial.C (v i) * Polynomial.X + Polynomial.C (p₀ i)) F with hP
  have heval : ∀ t : ℝ, P.eval t = eval (fun i => p₀ i + t * v i) F := fun t => by
    simp only [hP, aeval_def, polynomial_eval_eval₂, eval, coe_eval₂Hom]
    congr 1
    · ext
      simp
    · ext i
      simp
      ring
  have hP0 : P ≠ 0 := fun h => ht₀ (by rw [← heval, h, Polynomial.eval_zero])
  refine (Finset.card_le_card (t := P.roots.toFinset) fun t ht => ?_).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans
      ((aeval_natDegree_le F hF _ fun i => Polynomial.natDegree_linear_le).trans_eq (mul_one d))))
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def, heval]
  exact (Finset.mem_filter.1 ht).2
