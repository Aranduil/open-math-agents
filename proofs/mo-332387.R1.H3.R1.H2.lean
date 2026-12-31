import OMAReductions.R_mo_332387_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_332387_R1_H3_R1_H2

open OMA.S_mo_332387

private noncomputable def polyToMv0 : Polynomial ℚ →+* MvPolynomial (Option (Fin 0)) ℚ :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X none)

private noncomputable def mv0ToPoly : MvPolynomial (Option (Fin 0)) ℚ →+* Polynomial ℚ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)

private lemma mv0ToPoly_comp_polyToMv0 :
    mv0ToPoly.comp polyToMv0 = RingHom.id (Polynomial ℚ) := by
  ext <;> simp [mv0ToPoly, polyToMv0]

private lemma polyToMv0_ne_zero {p : Polynomial ℚ} (hp : p ≠ 0) :
    polyToMv0 p ≠ 0 := by
  intro h
  apply hp
  have h1 : mv0ToPoly (polyToMv0 p) = 0 := by rw [h, map_zero]
  have h2 : (mv0ToPoly.comp polyToMv0) p = p := by
    rw [mv0ToPoly_comp_polyToMv0]
    rfl
  exact h2.symm.trans h1

private lemma aeval_polyToMv0 (a : ℝ) (x : Vec 0) (p : Polynomial ℚ) :
    MvPolynomial.aeval (fun i : Option (Fin 0) => Option.elim i a x) (polyToMv0 p) =
      Polynomial.aeval a p := by
  let φ : Polynomial ℚ →+* ℝ :=
    (MvPolynomial.aeval (fun i : Option (Fin 0) => Option.elim i a x)).toRingHom.comp polyToMv0
  let ψ : Polynomial ℚ →+* ℝ := (Polynomial.aeval a).toRingHom
  suffices h : φ = ψ from DFunLike.congr_fun h p
  ext <;> simp [φ, ψ, polyToMv0]

private lemma algebraic_mem_integratedNumbers (a : ℝ)
    (ha : ∃ p : Polynomial ℚ, p ≠ 0 ∧ Polynomial.aeval a p = 0) :
    a ∈ integratedNumbers := by
  rcases ha with ⟨p, hp, hap⟩
  refine IA.algebraic analyticAt_const (polyToMv0 p) (polyToMv0_ne_zero hp) ?_
  exact Filter.Eventually.of_forall (fun x => by rw [aeval_polyToMv0, hap])

private lemma neg_one_mem_integratedNumbers : (-1 : ℝ) ∈ integratedNumbers := by
  apply algebraic_mem_integratedNumbers
  refine ⟨Polynomial.X + 1, ?_, ?_⟩
  · exact Polynomial.X_add_C_ne_zero 1
  · simp

end OMA.P_mo_332387_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_332387_R1_H3_R1.H2 := by
  refine ⟨OMA.P_mo_332387_R1_H3_R1_H2.algebraic_mem_integratedNumbers, ?_, ?_⟩
  · intro a b ha hb
    have hadd : a + b ∈ OMA.S_mo_332387.integratedNumbers := OMA.S_mo_332387.IA.add ha hb
    have hmul : a * b ∈ OMA.S_mo_332387.integratedNumbers := OMA.S_mo_332387.IA.mul ha hb
    have hnegb : (-1 : ℝ) * b ∈ OMA.S_mo_332387.integratedNumbers :=
      OMA.S_mo_332387.IA.mul OMA.P_mo_332387_R1_H3_R1_H2.neg_one_mem_integratedNumbers hb
    have hsub : a - b ∈ OMA.S_mo_332387.integratedNumbers := by
      have h := OMA.S_mo_332387.IA.add ha hnegb
      have hfn : ((fun _ : OMA.S_mo_332387.Vec 0 => a) +
          (fun _ : OMA.S_mo_332387.Vec 0 => (-1 : ℝ) * b)) =
          (fun _ : OMA.S_mo_332387.Vec 0 => a - b) := by
        funext x
        dsimp
        ring
      rw [hfn] at h
      exact h
    exact ⟨hadd, hsub, hmul⟩
  · intro a ha ha0
    exact OMA.S_mo_332387.IA.inv ha ha0
