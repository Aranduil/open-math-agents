import OMAStatements.S_mo_271750
import Mathlib

namespace OMA.P_mo_271750
open OMA.S_mo_271750

lemma form_eq (u v : Fin 4 → ℂ) :
    sympForm u v = u 0 * v 3 + u 1 * v 2 - u 2 * v 1 - u 3 * v 0 := by
  simp [sympForm, sympJ, dotProduct, Matrix.mulVec, Fin.sum_univ_four] 
  ring

lemma hT : sympJ.transpose = -sympJ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sympJ]

lemma hJJ : sympJ * sympJ = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sympJ, Matrix.mul_apply, Fin.sum_univ_four]

lemma hdet : sympJ.det ≠ 0 := by
  intro h0
  have h := congrArg Matrix.det hJJ
  rw [Matrix.det_mul, h0, Matrix.det_neg, Matrix.det_one] at h
  norm_num at h

noncomputable def B : LinearMap.BilinForm ℂ (Fin 4 → ℂ) := Matrix.toBilin' sympJ

lemma B_apply (u v : Fin 4 → ℂ) : B u v = sympForm u v := Matrix.toBilin'_apply' _ _ _

lemma hnd : B.Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.2 hdet

lemma halt : B.IsAlt := by
  intro u
  rw [B_apply, form_eq]
  ring

lemma hrefl : B.IsRefl := LinearMap.BilinForm.IsAlt.isRefl halt

lemma orth_eq (V : Submodule ℂ (Fin 4 → ℂ)) : sympOrth V = B.orthogonal V := by
  ext v
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h u hu
    rw [B_apply]
    exact h u hu
  · intro h u hu
    rw [← B_apply]
    exact h u hu

lemma mem_orth (V : Submodule ℂ (Fin 4 → ℂ)) (v : Fin 4 → ℂ) :
    v ∈ sympOrth V ↔ ∀ u ∈ V, sympForm u v = 0 := Iff.rfl

lemma hspan (w : Fin 4 → ℂ) :
    w ∈ Submodule.span ℂ ({Pi.single 0 (1 : ℂ), Pi.single 1 (1 : ℂ)} : Set (Fin 4 → ℂ)) ↔
      w 2 = 0 ∧ w 3 = 0 := by
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨c, d, rfl⟩
    simp
  · rintro ⟨h2, h3⟩
    refine ⟨w 0, w 1, ?_⟩
    funext i
    fin_cases i <;> simp [h2, h3]

end OMA.P_mo_271750

open OMA.S_mo_271750 OMA.P_mo_271750 in
/-- Identify sympOrth with the orthogonal of the nondegenerate alternating bilinear form of the matrix J and use the dimension and double-orthogonal formulas; the remaining parts are explicit coordinate computations. -/
theorem OMA.solution : type_of% @OMA.S_mo_271750.main := by
  refine ⟨hT, hJJ, fun u => by rw [form_eq]; ring, ?_, ?_, ?_⟩
  · intro u hu
    have h0 := hu (Pi.single 3 1)
    have h1 := hu (Pi.single 2 1)
    have h2 := hu (Pi.single 1 1)
    have h3 := hu (Pi.single 0 1)
    rw [form_eq] at h0 h1 h2 h3
    simp at h0 h1 h2 h3
    funext i
    fin_cases i <;> simp [h0, h1, h2, h3]
  · intro V
    have e1 : Module.finrank ℂ (sympOrth V) = Module.finrank ℂ (B.orthogonal V) :=
      congrArg (fun W : Submodule ℂ (Fin 4 → ℂ) => Module.finrank ℂ W) (orth_eq V)
    refine ⟨?_, by rw [orth_eq V, orth_eq]; exact LinearMap.BilinForm.orthogonal_orthogonal hnd hrefl V⟩
    rw [e1, LinearMap.BilinForm.finrank_orthogonal hnd V]
    have h4 : Module.finrank ℂ (Fin 4 → ℂ) = 4 := by simp
    have hle : Module.finrank ℂ V ≤ Module.finrank ℂ (Fin 4 → ℂ) := Submodule.finrank_le V
    omega
  · ext v
    rw [hspan]
    constructor
    · intro hv
      rw [mem_orth] at hv
      have e1 := hv (Pi.single 0 1) (Submodule.subset_span (Set.mem_insert _ _))
      have e2 := hv (Pi.single 1 1)
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      rw [form_eq] at e1 e2
      simp at e1 e2
      exact ⟨e2, e1⟩
    · rintro ⟨h2, h3⟩
      rw [mem_orth]
      intro u hu
      rw [hspan] at hu
      rw [form_eq, hu.1, hu.2, h2, h3]
      ring
