import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1

-- Credit: @eetswa7, with OpenAI Dot agents.
-- Reconstructed after workspace reset from the previously accepted local checker statements.
-- The quadric bound used in H1's proof is credited separately to @ordinarybob.

namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1

open Finset MvPolynomial

def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 < p →
    ∀ F : MvPolynomial (Fin 4) (ZMod p), F.totalDegree ≤ 3 →
    ∀ B : Finset (Fin 4 → ZMod p), Green68.MeetsLinesInAtMost 2 B →
    (∀ x ∈ B, eval x F = 0) →
    (∀ x ∈ B, ∀ v : Fin 4 → ZMod p, v ≠ 0 →
      ∃ t : ZMod p, eval (x + t • v) F ≠ 0) →
    ∃ A : Finset (Fin 4 → ZMod p), A ⊆ B ∧
      (∀ i : Fin 4, Set.InjOn (fun x : Fin 4 → ZMod p => x ∘ i.succAbove)
        (A : Set (Fin 4 → ZMod p))) ∧
      (∀ x ∈ A, ∀ i : Fin 4, eval x (pderiv i F) ≠ 0) ∧
      B.card ≤ 16*A.card+64*p^2

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime], 3 < p →
    ∀ B : Finset (Fin 4 → ZMod p), Green68.MeetsLinesInAtMost 2 B →
    ∀ F : MvPolynomial (Fin 4) (ZMod p), Irreducible F → F.totalDegree = 3 →
    (∀ x ∈ B, eval x F = 0) →
    (∀ x ∈ B, ∀ v : Fin 4 → ZMod p, v ≠ 0 →
      ∃ t : ZMod p, eval (x + t • v) F ≠ 0) →
    (∀ x ∈ B, ∀ i : Fin 4, eval x (pderiv i F) ≠ 0) →
    (∀ i : Fin 4, Set.InjOn (fun x : Fin 4 → ZMod p => x ∘ i.succAbove) (B : Set (Fin 4 → ZMod p))) →
    (∃ i : Fin 4, F.degreeOf i ≤ 1) →
    (B.card : ℝ) ≤ C * (p : ℝ)^(2+ε)

def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime], 3 < p →
    ∀ B : Finset (Fin 4 → ZMod p), Green68.MeetsLinesInAtMost 2 B →
    ∀ F : MvPolynomial (Fin 4) (ZMod p), Irreducible F → F.totalDegree = 3 →
    (∀ x ∈ B, eval x F = 0) →
    (∀ x ∈ B, ∀ v : Fin 4 → ZMod p, v ≠ 0 →
      ∃ t : ZMod p, eval (x + t • v) F ≠ 0) →
    (∀ x ∈ B, ∀ i : Fin 4, eval x (pderiv i F) ≠ 0) →
    (∀ i : Fin 4, Set.InjOn (fun x : Fin 4 → ZMod p => x ∘ i.succAbove) (B : Set (Fin 4 → ZMod p))) →
    (∀ i : Fin 4, 2 ≤ F.degreeOf i) →
    (B.card : ℝ) ≤ C * (p : ℝ)^(2+ε)

theorem main : H1 → H2 → H3 →
    OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1.H2 := by
  intro hcore hlow hhigh ε hε
  obtain ⟨C₂,h₂⟩ := hlow ε hε
  obtain ⟨C₃,h₃⟩ := hhigh ε hε
  let D := max 0 (max C₂ C₃)
  have hD : 0 ≤ D := le_max_left _ _
  refine ⟨16*D+64,?_⟩
  intro p hp B hcap F hirr hdeg hzero hline hsmooth
  have hp1 : (1:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp.out.one_lt.le
  have hp2 : (p:ℝ)^2 ≤ (p:ℝ)^(2+ε) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  by_cases hlarge : 3 < p
  · obtain ⟨A,hAB,hproj,hder,hsize⟩ := hcore p hlarge F (by omega) B hcap hzero hline
    have hAcap : Green68.MeetsLinesInAtMost 2 A := fun S hS hScard => hcap S (hS.trans hAB) hScard
    have hA : (A.card:ℝ) ≤ D*(p:ℝ)^(2+ε) := by
      by_cases h : ∃ i : Fin 4, F.degreeOf i ≤ 1
      · exact (h₂ p hlarge A hAcap F hirr hdeg (fun x hx => hzero x (hAB hx))
          (fun x hx => hline x (hAB hx)) hder hproj h).trans
          (mul_le_mul_of_nonneg_right ((le_max_left C₂ C₃).trans (le_max_right 0 _)) (by positivity))
      · have hh : ∀ i : Fin 4, 2 ≤ F.degreeOf i := by
          intro i; by_contra! hi
          exact h ⟨i,by omega⟩
        exact (h₃ p hlarge A hAcap F hirr hdeg (fun x hx => hzero x (hAB hx))
          (fun x hx => hline x (hAB hx)) hder hproj hh).trans
          (mul_le_mul_of_nonneg_right ((le_max_right C₂ C₃).trans (le_max_right 0 _)) (by positivity))
    calc
      (B.card:ℝ) ≤ 16*(A.card:ℝ)+64*(p:ℝ)^2 := by exact_mod_cast hsize
      _ ≤ 16*(D*(p:ℝ)^(2+ε))+64*(p:ℝ)^(2+ε) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num)) (mul_le_mul_of_nonneg_left hp2 (by norm_num))
      _ = (16*D+64)*(p:ℝ)^(2+ε) := by ring
  · have hbound : B.card ≤ p^4 := by simpa using B.card_le_univ
    have hsmall : (p:ℝ) ≤ 3 := by exact_mod_cast (show p ≤ 3 by omega)
    have hbound' : (B.card:ℝ) ≤ 9*(p:ℝ)^2 := by
      have hnat : (B.card:ℝ) ≤ (p:ℝ)^4 := by exact_mod_cast hbound
      have hh : (p:ℝ)^2 ≤ 9 := by nlinarith
      calc
        _ ≤ (p:ℝ)^4 := hnat
        _ = (p:ℝ)^2*(p:ℝ)^2 := by ring
        _ ≤ 9*(p:ℝ)^2 := mul_le_mul_of_nonneg_right hh (by positivity)
    calc
      _ ≤ 9*(p:ℝ)^2 := hbound'
      _ ≤ 9*(p:ℝ)^(2+ε) := mul_le_mul_of_nonneg_left hp2 (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1

