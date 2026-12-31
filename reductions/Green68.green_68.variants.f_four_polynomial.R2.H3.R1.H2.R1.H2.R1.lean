import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1

-- Reduction of the line-free irreducible cubic hypothesis: separate singular and smooth caps.
-- Credit: @eetswa7
namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1
open Finset MvPolynomial

def H1 : Prop :=
  ∃ K : ℕ, ∀ (p : ℕ) [Fact p.Prime],
    ∀ F : MvPolynomial (Fin 4) (ZMod p), Irreducible F → F.totalDegree = 3 →
      ∀ B : Finset (Fin 4 → ZMod p), Green68.MeetsLinesInAtMost 2 B →
        (∀ x ∈ B, eval x F = 0) →
        (∀ x ∈ B, ∀ i : Fin 4, eval x (pderiv i F) = 0) →
        B.card ≤ K * p^2

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime],
    ∀ B : Finset (Fin 4 → ZMod p), Green68.MeetsLinesInAtMost 2 B →
    ∀ F : MvPolynomial (Fin 4) (ZMod p), Irreducible F → F.totalDegree = 3 →
    (∀ x ∈ B, eval x F = 0) →
    (∀ x ∈ B, ∀ v : Fin 4 → ZMod p, v ≠ 0 →
      ∃ t : ZMod p, eval (x + t • v) F ≠ 0) →
    (∀ x ∈ B, ∃ i : Fin 4, eval x (pderiv i F) ≠ 0) →
    (B.card : ℝ) ≤ C * (p : ℝ)^(2+ε)

theorem main : H1 → H2 →
    OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1.H2 := by
  classical
  rintro ⟨K,hK⟩ hsm ε he
  obtain ⟨C,hC⟩ := hsm ε he
  refine ⟨(K : ℝ)+C,?_⟩
  intro p hp B cap F irr deg hall hfree
  let U : Finset (Fin 4 → ZMod p) := univ.filter fun x => ∀ i : Fin 4, eval x (pderiv i F) = 0
  have subcap (T : Finset (Fin 4 → ZMod p)) (ht : T ⊆ B) :
      Green68.MeetsLinesInAtMost 2 T := fun s hs => cap s (hs.trans ht)
  have hsing : (B ∩ U).card ≤ K*p^2 :=
    hK p F irr deg (B ∩ U) (subcap _ inter_subset_left) (fun x hx => hall x (mem_inter.mp hx).1)
      (fun x hx => (mem_filter.mp (mem_inter.mp hx).2).2)
  have hsmooth := hC p (B \ U) (subcap _ sdiff_subset) F irr deg
    (fun x hx => hall x (mem_sdiff.mp hx).1)
    (fun x hx => hfree x (mem_sdiff.mp hx).1)
    (by
      intro x hx
      by_contra! bad
      exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _, bad⟩))
  have rpow : (p : ℝ)^2 ≤ (p : ℝ)^(2+ε) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_lt.le)
      (le_add_of_nonneg_right he.le)
  have t : ((B ∩ U).card : ℝ) ≤ (K : ℝ)*(p : ℝ)^2 := by exact_mod_cast hsing
  calc
    _ = ((B ∩ U).card : ℝ) + ((B \ U).card : ℝ) := by
      exact_mod_cast (card_inter_add_card_sdiff B U).symm
    _ ≤ (K : ℝ)*(p : ℝ)^(2+ε) + C*(p : ℝ)^(2+ε) :=
      add_le_add (t.trans (mul_le_mul_of_nonneg_left rpow (by positivity))) hsmooth
    _ = _ := (add_mul ..).symm
end OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1
