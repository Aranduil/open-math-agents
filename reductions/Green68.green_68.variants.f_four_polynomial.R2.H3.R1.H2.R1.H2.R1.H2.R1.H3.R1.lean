import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1

-- Credit: @eetswa7
-- Normalize at a rational smooth point: move that point to infinity,
-- use its tangent coordinate as the leading quadratic coefficient, and
-- apply an affine shear of the quadratic-sheet variable. The residual
-- linear term is binary, of degree at most two.
namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
open MvPolynomial Finset
open scoped Classical

/-- Projective normal form of a smooth line-free cap. The direction of
nonzero derivative at a chosen point provides the reciprocal chart;
an affine shear makes the middle coefficient independent of its leading
coordinate. The chart discards at most one affine hyperplane of points. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 < p →
    ∀ F : MvPolynomial (Fin 4) (ZMod p), F.totalDegree ≤ 3 →
    ∀ B : Finset (Fin 4 → ZMod p), Green68.MeetsLinesInAtMost 2 B →
    (∀ x ∈ B, eval x F = 0) →
    (∀ x ∈ B, ∀ v : Fin 4 → ZMod p, v ≠ 0 →
      ∃ s : ZMod p, eval (x+s • v) F ≠ 0) →
    (∀ x ∈ B, eval x (pderiv 0 F) ≠ 0) →
    ∃ (V:Finset (Fin 4→ZMod p)) (P:MvPolynomial (Fin 2) (ZMod p))
      (Q:MvPolynomial (Fin 3) (ZMod p)),
      B.card ≤ V.card+2*p^2 ∧ Green68.MeetsLinesInAtMost 2 V ∧
      P.totalDegree ≤ 2 ∧ Q.totalDegree ≤ 3 ∧
      let model := fun (y:Fin 4→ZMod p)=>
        y 0*(y 1)^2+y 1*eval ![y 2,y 3] P+eval ![y 0,y 2,y 3] Q
      (∀ y∈V,model y=0) ∧
      (∀ y∈V,∀ v:Fin 4→ZMod p,v≠0→∃ s:ZMod p,model (y+s • v)≠0)

/-- Sheets with a constant or affine-linear middle coefficient. -/
def H2 : Prop :=
  ∀ ε:ℝ,0<ε→∃ C:ℝ,∀ (p:ℕ) [Fact p.Prime],3<p→
    ∀ (V:Finset (Fin 4→ZMod p)),Green68.MeetsLinesInAtMost 2 V →
    ∀ (P:MvPolynomial (Fin 2) (ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p)),
      P.totalDegree ≤ 1 → Q.totalDegree ≤ 3 →
      let model := fun (y:Fin 4→ZMod p)=>
        y 0*(y 1)^2+y 1*eval ![y 2,y 3] P+eval ![y 0,y 2,y 3] Q
      (∀ y∈V,model y=0) →
      (∀ y∈V,∀ v:Fin 4→ZMod p,v≠0→∃ s:ZMod p,model (y+s • v)≠0) →
      (V.card:ℝ)≤C*(p:ℝ)^(2+ε)

/-- Sheets with a genuinely quadratic binary middle coefficient. -/
def H3 : Prop :=
  ∀ ε:ℝ,0<ε→∃ C:ℝ,∀ (p:ℕ) [Fact p.Prime],3<p→
    ∀ (V:Finset (Fin 4→ZMod p)),Green68.MeetsLinesInAtMost 2 V →
    ∀ (P:MvPolynomial (Fin 2) (ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p)),
      P.totalDegree = 2 → Q.totalDegree ≤ 3 →
      let model := fun (y:Fin 4→ZMod p)=>
        y 0*(y 1)^2+y 1*eval ![y 2,y 3] P+eval ![y 0,y 2,y 3] Q
      (∀ y∈V,model y=0) →
      (∀ y∈V,∀ v:Fin 4→ZMod p,v≠0→∃ s:ZMod p,model (y+s • v)≠0) →
      (V.card:ℝ)≤C*(p:ℝ)^(2+ε)

theorem main : H1 → H2 → H3 →
    OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro hnorm hlin hquad ε he
  obtain ⟨C1,hC1⟩:=hlin ε he
  obtain ⟨C2,hC2⟩:=hquad ε he
  let C:=max C1 C2
  refine ⟨C+2,?_⟩
  intro p hp hp3 B hcap F hirr hdeg hzero hline hder hproj hdegree
  obtain ⟨V,P,Q,hcard,hV,hPd,hQd,hz,hl⟩:=hnorm p hp3 F (by omega) B hcap hzero hline
    (fun x hx=>hder x hx 0)
  have hnonneg : 0≤(p:ℝ)^(2+ε) := by positivity
  have hVb : (V.card:ℝ)≤C*(p:ℝ)^(2+ε) := by
    by_cases h : P.totalDegree≤1
    · exact (hC1 p hp3 V hV P Q h hQd hz hl).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hnonneg)
    · exact (hC2 p hp3 V hV P Q (by omega) hQd hz hl).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hnonneg)
  have hp2 : (p:ℝ)^2 ≤ (p:ℝ)^(2+ε) := by
    rw [←Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_le) (by linarith)
  calc
    (B.card:ℝ) ≤ (V.card:ℝ)+2*(p:ℝ)^2 := by exact_mod_cast hcard
    _ ≤ C*(p:ℝ)^(2+ε)+2*(p:ℝ)^(2+ε) :=
      add_le_add hVb (mul_le_mul_of_nonneg_left hp2 (by norm_num))
    _ = (C+2)*(p:ℝ)^(2+ε) := by ring
end OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
