import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R2
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
A homogeneous equation from singular evaluation matrices.

If the evaluation rows spanned the entire coordinate space, a basis
chosen among them would give an invertible evaluation matrix. A nonzero
functional annihilating their span therefore exists. Its coordinates
give a linear combination of the forms that vanishes on the given set.
Linear independence ensures that this polynomial is nonzero.
-/

open MvPolynomial

private lemma properSpan {r : ℕ} {ι : Type} (v : ι → Fin r → ℂ)
    (h : ∀ a : Fin r → ι, (Matrix.of fun i l => v (a i) l).det = 0) :
    Submodule.span ℂ (Set.range v) < ⊤ := by
  classical
  apply lt_top_iff_ne_top.mpr
  intro full
  obtain ⟨κ, a, _, ha, hi⟩ := exists_linearIndependent' ℂ v
  have : Finite κ := hi.finite
  let _ : Fintype κ := Fintype.ofFinite κ
  have hc : Fintype.card (Fin r) = Fintype.card κ := by
    rw [← finrank_span_eq_card hi, ha, full, finrank_top, Module.finrank_pi]
  let e := Fintype.equivOfCardEq hc
  let M : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i l => v (a (e i)) l
  have rows : LinearIndependent ℂ M.row := hi.comp e e.injective
  exact (Matrix.nonsingular_iff_det_ne_zero.mp
    (Matrix.Nonsingular.of_linearIndependent_row rows)) (h (a ∘ e))

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R2.H2 := by
  classical
  intro j e r p _ hp hom S hdet
  let v : S → Fin r → ℂ := fun z i => eval z.val (p i)
  have small := properSpan v (fun a => hdet (fun i => (a i).val) (fun i => (a i).property))
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_lt_top _ small
  obtain ⟨c, rfl⟩ := (dotProductEquiv ℂ (Fin r)).surjective f
  refine ⟨∑ i, c i • p i, ?_, ?_, ?_⟩
  · intro hz
    have hc : c = 0 := funext (Fintype.linearIndependent_iff.mp hp c hz)
    exact hf (hc ▸ map_zero (dotProductEquiv ℂ (Fin r)))
  · exact (homogeneousSubmodule (Fin (j+2)) ℂ e).sum_mem fun i _ =>
      (homogeneousSubmodule (Fin (j+2)) ℂ e).smul_mem (c i) (hom i)
  · intro z hz
    have hv : ∑ i, c i * eval z (p i) = 0 :=
      hker (Submodule.subset_span (Set.mem_range_self (⟨z, hz⟩ : S)))
    simpa only [map_sum, smul_eq_C_mul, map_mul, eval_C] using hv
